"""Fresh projects for comparing indexed real calculations with the public list proof."""

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from tests.formal_functions import inspect, mathlib_environment, preview, recover
from tests.formal_proofs import summarize
from tests.formal_scalars import EXAMPLES, PROBE, command
from tests.qualification_explicit import unique
from tools.formal_projects import require


SQUARES = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Algebra.Order.BigOperators.Group.Finset")
LOSS = ("Polynomials", "Sample.Squares", "Mathlib.Data.Fin.Basic")


def normalized(stem, names):
    """Compile the given polynomial identities without importing their Lean reference."""
    path = EXAMPLES / (stem + ".lath")
    request = [dict(unit=path.name, source=path.read_text(encoding="utf-8"), budget=512)]
    [result] = json.loads(command([PROBE, "compile"], payload=json.dumps(request).encode()),
                          object_pairs_hook=unique)
    output = result["emission"]
    require(result["state"] == "pending" and result["verified"] is False
            and not result["diagnostics"] and output["names"] == list(names)
            and len(result["derivations"]) == len(names)
            and output["code"].startswith("import Mathlib.Data.Real.Basic\n"),
            f"Unexpected polynomial statements in {stem}")
    return result


@dataclass(frozen=True)
class Manuscript:
    name: str
    text: str
    reference: str
    emitted: str
    recovered: str

    @classmethod
    def read(cls, module, imports):
        name = module.split(".")[-1]
        source = (EXAMPLES / (name + ".lath")).read_text(encoding="utf-8")
        target = (EXAMPLES / (name + ".lean")).read_text(encoding="utf-8")
        out = preview(source, library=imports)["emission"]
        require(out["module"] == module, "Changed local module")
        other = recover(out, library=imports)["emission"]
        require(out["names"] == other["names"], "Changed recovered declarations")
        return cls(module, source, target, out["code"], other["code"])


class Project:
    """Only the public pin and this project's own freshly checked modules are visible."""

    def __init__(self, path, env):
        self.root = Path(path).resolve(strict=True)
        self.env = dict(env, LEAN_PATH=str(self.root) + os.pathsep + env["LEAN_PATH"])

    def build(self, name, code):
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*(\.[A-Za-z][A-Za-z0-9]*)*", name),
                "Unexpected project path")
        source = Path(*name.split(".")).with_suffix(".lean")
        binary = source.with_suffix(".olean")
        (self.root / source.parent).mkdir(parents=True, exist_ok=True)
        with (self.root / source).open("x", encoding="utf-8") as stream:
            stream.write(code)
        require(not (self.root / binary).exists(), "Stale project artifact")
        proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", binary, source],
                              cwd=self.root, env=self.env, capture_output=True, timeout=240)
        output = proc.stdout + proc.stderr
        require(proc.returncode == 0 and not output.strip() and (self.root / binary).is_file(),
                f"Could not build {name}: {output[-1400:]!r}")
        print("  module", name, "source", sha256(code.encode()).hexdigest(), flush=True)


def projects(cls, *manuscripts):
    """Keep reference dependencies separate from the generated ones throughout the test."""
    env = mathlib_environment()
    reference, generated = (Project(cls.enterClassContext(tempfile.TemporaryDirectory()), env)
                            for _ in range(2))
    reference.build("Polynomials", (EXAMPLES / "Polynomials.lean").read_text(encoding="utf-8"))
    rows = normalized("Polynomials", ("oneRow", "rationalRow"))
    generated.build("Polynomials", rows["emission"]["code"])
    for m in manuscripts:
        require(m.emitted == m.recovered, f"Changed round trip for {m.name}")
        reference.build(m.name, m.reference)
        generated.build(m.name, m.emitted)
    return reference, generated


def checked(test, expected, reference, generated, manuscript):
    rows = inspect(manuscript.reference, expected, (), environment=reference.env)
    for endpoint in (manuscript.emitted, manuscript.recovered):
        found = inspect(endpoint, expected, (), environment=generated.env)
        for name in expected:
            test.assertEqual(summarize(found[name]), summarize(rows[name]), name)
    return rows


def constants(row):
    return {n["name"] for n in row["bodyExpr"]["nodes"] if n["kind"] == "const"}


def links(term):
    result = []
    while term[0] == "Trans.trans":
        _, term, last = term
        result.append(last)
    return [term, *reversed(result)]
