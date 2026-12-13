"""Check the public index against a fixed, independent Lean extraction."""

import hashlib
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "docs/specification/theorem-index.json"
LEAN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"


def run(*command):
    proc = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=120)
    if proc.returncode or proc.stderr:
        raise AssertionError(f"{command} failed\n{proc.stderr.decode()}\n{proc.stdout.decode()}")
    return proc.stdout


def unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("Duplicate key in theorem index")
    return fields


def verify_signatures():
    """Return one name per specialization, in the checked lookup order."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    mathlib, = [row for row in manifest["packages"] if row["name"] == "mathlib"]
    if mathlib["rev"] != MATHLIB or (ROOT / "lean-toolchain").read_text().strip() != LEAN:
        raise AssertionError("The project pins differ from the qualified index")
    if run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip() != MATHLIB:
        raise AssertionError("The installed Mathlib revision differs from the project pin")
    if run("lake", "env", "lean", "--githash").decode().strip() != LEAN_COMMIT:
        raise AssertionError("The installed Lean revision differs from the qualified toolchain")

    # The file and its arguments are constant. No index field can supply code,
    # a theorem name or an import to this independent kernel check.
    transcript = run("lake", "env", "lean", "tests/IndexSignatures.lean")
    extracted = json.loads(transcript, object_pairs_hook=unique_fields)
    # Stable sorting preserves the extractor's natural, real specialization order.
    expected = sorted(extracted, key=lambda row: row["name"])
    data = json.loads(INDEX.read_bytes(), object_pairs_hook=unique_fields)
    rows = data.pop("theorems")
    if (data != dict(format="lath.index", version=1, lean=LEAN, mathlib=MATHLIB)
            or type(data["version"]) is not int):
        raise AssertionError("Wrong index schema or theorem source")
    if len(rows) != len(expected) or len(rows) != 46:
        raise AssertionError(f"Expected 46 signatures, found Lean={len(expected)}, index={len(rows)}")
    for i, (indexed, checked) in enumerate(zip(rows, expected)):
        if indexed != checked:
            raise AssertionError(f"Signature {i} differs\nindex {indexed}\nLean {checked}")
    digest = hashlib.sha256(transcript).hexdigest()
    print(f"Kernel checked {len(rows)} specializations with Lean {LEAN_COMMIT}, "
          f"Mathlib {MATHLIB}, extraction SHA-256 {digest}")
    return [row["name"] for row in expected]
