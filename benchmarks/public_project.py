"""Deterministic public project for section C. Generate source, never verdicts."""

from hashlib import sha256
from pathlib import Path


# Numbering is topological. M03 uses the two different paths to M00.
# M10 and its nine clients are the dependency edit cohort.
PACKAGES = ("Base", "Left", "Right")
DOMAINS = ("logic", "sets", "natural", "algebra", "analysis")
LOCK_ORDER = ("vendor/Left/vendor/Base", "vendor/Right/vendor/Base",
              "vendor/Left", "vendor/Right", ".")


def imports(index):
    if index < 4:
        return ((), (0,), (0,), (1, 2))[index]
    if index < 10 or index % 10 == 0:
        return (3,)
    return (index - index % 10,)


def module(index):
    name = f"M{index:02d}"
    return PACKAGES[index] + "." + name if index < 3 else name


def manifest(name, dependencies):
    text = f'schema = 1\n[package]\nname = "{name}"\nversion = "1.0.0"\n'
    if dependencies:
        text += "[dependencies]\n"
    for package in dependencies:
        text += f'{package} = {{ path = "vendor/{package}", version = "1.0.0" }}\n'
    return text


def manuscript(index, alternate=False, *, standalone=False):
    """Four declarations per domain. Each import supplies proof evidence."""
    parents = () if standalone else imports(index)
    lines = [f"import {module(i)}" for i in parents]
    for j in range(4):
        suffix = f"{index:02d}_{j}"
        reason = "  take n\n  by reflexivity"
        if j < len(parents):
            source = parents[j]
            reason = f"  by {module(source)}.natural{source:02d}_0"
        if alternate and j == 0:
            # Same claim and source context. Only the proof changes.
            reason = "  take n\n  by reflexivity"
        lines.append(f"""lemma logic{suffix}
  let P : Prop
  assume p : P
  show P
proof
  by p
end
lemma sets{suffix}
  let A, B : Set ℝ
  show A ⊆ A ∪ B
proof
  take x
  assume member : x ∈ A
  prove left
  by member
end
lemma natural{suffix}
  show ∀ n : ℕ, n = n
proof
{reason}
end
lemma algebra{suffix}
  let x, y : ℝ
  assume same : x = y
  show y = x
proof
  by symmetry
end
lemma analysis{suffix}
  let x : ℝ
  show x < x + 1
proof
  by adding one
end""")
    return "\n".join(lines) + "\n"


def project():
    """Two byte-identical physical copies of Base form one locked package."""
    files = {"lath.toml": manifest("Study", ("Left", "Right"))}
    for index, name in enumerate(("Left", "Right"), start=1):
        root = f"vendor/{name}/"
        files[root + "lath.toml"] = manifest(name, ("Base",))
        files[root + f"M{index:02d}.lath"] = manuscript(index)
        files[root + "vendor/Base/lath.toml"] = manifest("Base", ())
        files[root + "vendor/Base/M00.lath"] = manuscript(0)
    for index in range(3, 50):
        files[f"M{index:02d}.lath"] = manuscript(index)
    return files


def write(root: Path):
    """Require a fresh root. Locks are supplied by the exact host under test."""
    root.mkdir()
    for name, text in project().items():
        path = root / name
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("xb") as stream:
            stream.write(text.encode())


def edit(kind, index):
    if kind not in ("leaf", "dependency") or type(index) is not int or not 0 <= index < 100:
        raise ValueError("Unknown edit")
    target = 19 if kind == "leaf" else 10
    return f"M{target}.lath", manuscript(target, alternate=index % 2 == 0)


def batch():
    """Five independent files combined into one 100-declaration input."""
    return "".join(manuscript(i, standalone=True) for i in range(4, 9))


def inventory():
    files = project()
    files["batch"] = batch()
    for kind in ("leaf", "dependency"):
        for index in (0, 1):
            name, text = edit(kind, index)
            files[f"{kind}/{index}/{name}"] = text
    return {name: sha256(text.encode()).hexdigest() for name, text in sorted(files.items())}
