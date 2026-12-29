"""Typed expression fixtures for the v2 MIR contract. No Lean verdicts."""

from collections.abc import Callable
from fractions import Fraction

from tools.spec_catalog import ALIASES, PREVIEW_DOMAINS, PREVIEW_SIGNATURES
from tools.specification import Node


_FOLDS = {"term", "intersection", "sum", "product", "conjunction", "disjunction",
          "implication", "formula"}
_FORMULAS = {"formula", "quantified", "implication", "disjunction", "conjunction",
             "proposition", "comparison"}
EXPRESSIONS = _FOLDS | _FORMULAS | {
    "power", "expression", "composition", "atom", "absolute", "maximum", "cast", "reference", "NUM",
}
_TYPES = sorted({t for signature in PREVIEW_SIGNATURES for t in signature[1:]})
_OPERATORS = {}
for (_symbol, *_operands), _result in PREVIEW_SIGNATURES.items():
    _OPERATORS.setdefault(_symbol, []).append((*_operands, _result))


def _text(node):
    return node.text or "".join(_text(child) for child in node.children)


def lower(node: Node, bindings: dict[str, tuple[str, str | None]],
          origin: Callable[[Node], str], expected: str | None = None) -> list[dict]:
    """Preserve operand order and binding identities, even on a typing failure."""
    records = []
    defaults = {}

    def emit(source, op, *args, **extra):
        path = origin(source)
        key = "expr:" + path
        records.append(dict(id=key, kind="expression", origin=path, op=op,
                            args=list(args), **extra))
        return key

    def visit(part, scope):
        kind, c = part.kind, part.children
        if kind == "reference":
            name = _text(part)
            ref, typ = scope.get(name, (None, None))
            return emit(part, "reference", value=name, type=typ, **({"ref": ref} if ref else {}))
        if kind == "NUM":
            return emit(part, "number", value=part.text)
        if kind == "quantified":
            quantifier, name, _, domain, _, body = c
            path = origin(name)
            binder = dict(id="bind:" + path, kind="binder", origin=path, role="quantifier",
                          name=name.text, type=_text(domain),
                          status="invalid" if name.text in scope else "resolved")
            records.append(binder)
            typ = binder["type"] if binder["status"] == "resolved" else None
            local = {**scope, name.text: (binder["id"], typ)}
            return emit(part, _text(quantifier), visit(body, local), binder=binder["id"])
        if kind == "comparison":
            symbol = _text(c[1])
            key = emit(part, ALIASES.get(symbol, symbol), visit(c[0], scope), visit(c[2], scope))
            scalars = {
                t for ref, t in scope.values()
                if t in PREVIEW_DOMAINS and not ref.startswith("declaration:")
            }
            if len(scalars) == 1:
                defaults[key] = scalars.pop()
            return key
        if kind in _FOLDS:
            left = visit(c[0], scope)
            for tail in c[1:]:
                op, operand = tail.children
                parent = part if tail is c[-1] else tail
                left = emit(parent, ALIASES.get(op.text, op.text), left, visit(operand, scope))
            return left
        if kind == "composition":
            # Lower children in source order, then fold the operators from the right.
            functions = [visit(c[1], scope)] + [visit(t.children[1], scope) for t in c[2:-1]]
            right = functions.pop()
            for i in reversed(range(len(functions))):
                right = emit(c[i + 1] if i else part, "∘", functions[i], right)
            return right
        if kind == "maximum":
            x, y = (c[1], c[2]) if len(c) == 3 else (c[2], c[4])
            return emit(part, "max", visit(x, scope), visit(y, scope))
        if kind == "absolute":
            return emit(part, "abs", visit(c[1], scope))
        if kind == "cast":
            return emit(part, {"ℤ": "↑ℤ", "ℚ": "↑ℚ", "ℝ": "↑"}[c[4].text], visit(c[2], scope))
        if kind == "power" and len(c) == 2:
            if c[0].text == "-":
                return emit(part, "neg", visit(c[1], scope))
            return emit(part, "^ 2", visit(c[0], scope))
        if kind == "proposition" and c[0].text == "⊥":
            return emit(part, "⊥")
        if kind == "proposition" and c[0].text == "¬":
            return emit(part, "¬", visit(c[1], scope))
        if kind in ("expression", "proposition") and len(c) == 2:
            return emit(part, "apply", visit(c[0], scope), visit(c[1], scope))
        if kind == "atom" and len(c) == 5:
            return emit(part, "annotate", visit(c[1], scope), value=_text(c[3]))
        if kind in EXPRESSIONS and (len(c) == 1 or c[0].text == "("):
            return visit(c[0] if len(c) == 1 else c[1], scope)
        raise ValueError(f"Expected a complete expression, found {kind}")

    root = visit(node, bindings)
    if expected is None and node.kind in _FORMULAS:
        expected = "Prop"
    _resolve(records, root, expected, defaults)
    return records


def _signed(index, key):
    minus = False
    while (node := index[key])["op"] in ("annotate", "neg"):
        minus ^= node["op"] == "neg"
        key = node["args"][0]
    if node["op"] == "number":
        return ("-" if minus else "") + node["value"]
    return None


def _fraction(index, a, b):
    written = [_signed(index, k) for k in (a, b)]
    if None in written:
        return None
    result = {"written": written}
    digits = [s.removeprefix("-").lstrip("0") or "0" for s in written]
    if any(len(s) > 39 or int(s) >= 2**127 for s in digits):
        result["error"] = "fraction.range"
    elif digits[1] == "0":
        result["error"] = "fraction.zero_denominator"
    else:
        n, d = (-int(s) if w.startswith("-") else int(s)
                for s, w in zip(digits, written, strict=True))
        exact = Fraction(n, d)
        result["value"] = [str(exact.numerator), str(exact.denominator)]
    return result


def _resolve(records, root, expected, defaults):
    """Constrain catalog rows bottom up, then pass required operand types down."""
    index = {r["id"]: r for r in records}
    expressions = [r for r in records if r["kind"] == "expression"]
    choices = {}
    numeric = set()
    for r in expressions:
        key, op, args = r["id"], r["op"], r["args"]
        if op == "number":
            rows = [(t,) for t in PREVIEW_DOMAINS]
            numeric.add(key)
        elif op == "reference":
            rows = [(r["type"],)] if r["type"] else [(t,) for t in _TYPES]
        elif op == "annotate":
            rows = [(r["value"], r["value"])]
        elif "binder" in r:
            domain = index[r["binder"]]["type"]
            rows = [row[1:] for row in _OPERATORS[op] if row[0] == domain]
        else:
            rows = _OPERATORS[op]
        if op in ("+", "-", "*", "/", "neg", "^ 2") and all(a in numeric for a in args):
            numeric.add(key)
        possible = [{row[-1] for row in choices[a]} for a in args]
        rows = [row for row in rows if all(t in p for t, p in zip(row[:-1], possible, strict=True))]
        if op == "↑" and possible != [{"ℚ"}]:
            rows = [row for row in rows if row[0] == "ℕ"]
        # A standalone numeric comparison may use the sole scalar domain.
        # An annotation, cast or typed operand takes precedence over this default.
        if op in ("=", "≠", "<", "≤") and all(a in numeric for a in args):
            if key in defaults and any(row[0] == defaults[key] for row in rows):
                rows = [row for row in rows if row[0] == defaults[key]]
            elif len(rows) == 2 and "ℚ" in {row[0] for row in rows}:
                rows = [row for row in rows if row[0] != "ℚ"]
        choices[key] = rows

    required = {root: expected}
    for r in reversed(expressions):
        key = r["id"]
        r["expected"] = required[key]
        rows = choices[key]
        if r["expected"] is not None:
            rows = [row for row in rows if row[-1] == r["expected"]]
        choices[key] = rows
        for i, arg in enumerate(r["args"]):
            types = {row[i] for row in rows}
            required[arg] = types.pop() if len(types) == 1 else None
        if r["op"] == "annotate":
            required[r["args"][0]] = r["value"]

    for r in expressions:
        rows = choices[r["id"]]
        states = {index[arg]["status"] for arg in r["args"]}
        if "binder" in r:
            states.add(index[r["binder"]]["status"])
        if not rows or "invalid" in states:
            status = "invalid"
        elif "unknown" in states or (r["op"] == "reference" and not r.get("type")):
            status = "unknown"
        elif "ambiguous" in states or len(rows) > 1:
            status = "ambiguous"
        else:
            status = "resolved"
        if status == "resolved" and r["op"] == "/" and rows[0][-1] == "ℚ":
            if info := _fraction(index, *r["args"]):
                r["fraction"] = info
                if "error" in info:
                    status = "invalid"
        r["status"] = status
        r["type"] = rows[0][-1] if status == "resolved" else None
        if status == "resolved" and r["op"] in _OPERATORS:
            domain = [index[r["binder"]]["type"]] if "binder" in r else []
            r["signature"] = [r["op"], *domain, *rows[0]]
        if status == "ambiguous" and len(rows) > 1:
            r["candidates"] = sorted({t for row in rows for t in row[:-1] or row})
