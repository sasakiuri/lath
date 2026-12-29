"""Recognize public v1 syntax fixtures, independently of the reference compiler.

This test interpreter reads the closed grammar, never a manuscript-supplied
grammar. It does not elaborate terms, run Lean or establish proof validity.
"""

from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re
import tomllib

from tools.spec_catalog import METHODS, SIGNED_METHODS


DIRECTORY = Path(__file__).resolve().parents[1] / "docs" / "specification"
with (DIRECTORY / "grammar.toml").open("rb") as file:
    SPEC = tomllib.load(file)

GRAMMAR = {
    name: [alternative.split() for alternative in body.split(" | ")]
    for name, body in SPEC["grammar"].items()
}
PAIRS = SPEC["pairs"]
CONTROL = frozenset("admit auto by do exact fun have if Lean let match show sorry".split())
TOKEN = re.compile(
    r'(?P<space>[ \t]+)|(?P<comment>--[^\r\n]*)|(?P<NL>\r?\n)'
    r'|(?P<TEXT>"(?:[^"\\\x00-\x1f]|\\["\\])*")'
    r'|(?P<HOLE>\?[a-zA-Z][a-zA-Z0-9_]*)|(?P<NAME>[a-zA-Z][a-zA-Z0-9_]*)'
    r'|(?P<NUM>[0-9]+)|(?P<literal><=|[(){}.,:|_ℕℤℚℝ≠↑⊥↔→↦∧∨¬∀∃∈⊆∩∪∘•‖∑\[\]+=*×·^<≤>≥/-])'
)


@dataclass(frozen=True)
class Node:
    """A half-open UTF-8 range. Only leaf nodes carry source text."""

    kind: str
    start: int
    end: int
    children: tuple["Node", ...] = ()
    text: str = ""


def tokens(source: str):
    """Partition an unmodified source, including comments and blank lines."""
    pos = offset = 0
    while pos < len(source):
        match = TOKEN.match(source, pos)
        if not match:
            raise ValueError(f"Unexpected character at byte {offset}")
        word = match[0]
        end = offset + len(word.encode())
        kind = "literal" if word in CONTROL else match.lastgroup
        yield Node(kind, offset, end, text=word)
        offset, pos = end, match.end()


def _significant(source: str):
    content = False
    for token in tokens(source):
        if token.kind in ("space", "comment"):
            continue
        if token.kind == "NL" and not content:
            continue
        yield token
        content = token.kind != "NL"
    if content:
        end = len(source.encode())
        yield Node("NL", end, end)


def parse(source: str, production: str = "document") -> Node:
    """Match an entire positive fixture, consuming a virtual final NL as needed."""
    if production not in GRAMMAR:
        raise ValueError(f"Unknown production {production}")
    stream = tuple(_significant(source))
    furthest = 0

    def terminal(symbol, start):
        token = stream[start]
        if symbol == "METHOD":
            stop = start
            while stop < len(stream) and stream[stop].kind != "NL":
                stop += 1
            words = stream[start:stop]
            phrase = " ".join(w.text for w in words)
            if phrase in METHODS or phrase in SIGNED_METHODS:
                return Node(symbol, words[0].start, words[-1].end, words), stop
        elif symbol == token.kind or symbol == f'"{token.text}"':
            return token, start + 1
        return None

    @cache
    def match(symbol, start):
        nonlocal furthest
        furthest = max(furthest, start)
        if start >= len(stream):
            return None
        if symbol not in GRAMMAR:
            return terminal(symbol, start)
        for sequence in GRAMMAR[symbol]:
            pos = start
            children = []
            for part in sequence:
                item = part.rstrip("*?+")
                suffix = part[len(item):]
                initial = pos
                while found := match(item, pos):
                    child, pos = found
                    children.append(child)
                    if suffix not in ("*", "+"):
                        break
                if initial == pos and suffix not in ("*", "?"):
                    break
            else:
                return Node(symbol, children[0].start, children[-1].end, tuple(children)), pos
        return None

    try:
        result = match(production, 0)
        if result:
            tree, end = result
            if end == len(stream) or (end == len(stream) - 1 and stream[end].text == ""):
                return tree
        offset = stream[furthest].start if furthest < len(stream) else len(source.encode())
        raise ValueError(f"Expected {production} near byte {offset}")
    finally:
        match.cache_clear()
