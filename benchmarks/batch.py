"""Section C public batch. Source through AST or emission, before any Lean call."""

import argparse
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

from benchmarks import cold, goals, handshake, resident
from benchmarks.performance import PLAN, Observation, positive

from benchmarks.public_project import batch
from lath.backend import LeanWorker
from tests.qualification_derivations import DerivationTests, reference
from tests.qualification_explicit import ExplicitTests
from tests.qualification_lowering import LoweringTests
from tests.qualification_modules import unique
from tests.qualification_parser import ParserTests
from tools.install import digest
from tools import spec_scope as scope
from tools.spec_mir import export


SOURCE = "4b9c5dbc9afb634d344b327badf4c4f82f2423fee33aac504fa35f6d8cfa8b5d"
# Permit only the reviewed compiler output on the low-level Lean connection.
# The independent proof terms below supply the expected interpretation.
EMISSION = "82d74475560bea26d8f882b56abc372b816c3e95a833a0e05d74ede944d8939b"
UNIT = "Batch.lath"


def original():
    """Five explicit mathematical families with no inter-declaration dependencies."""
    families = (
        ("logic", "(Q : Prop) (h : Q) : Q := h"),
        ("sets", "(S T : Set ℝ) : S ⊆ S ∪ T := fun ⦃z⦄ h => Or.inl h"),
        ("natural", ": ∀ k : ℕ, k = k := fun k => (rfl : k = k)"),
        ("algebra", "(a b : ℝ) (e : a = b) : b = a := Eq.symm e"),
        ("analysis", "(y : ℝ) : y < y + 1 := lt_add_one y"),
    )
    names, lines = [], ["import Mathlib.Data.Real.Basic"]
    for i in range(4, 9):
        for j in range(4):
            for prefix, body in families:
                name = f"{prefix}{i:02}_{j}"
                names.append(name)
                lines.append(f"theorem {name} {body}")
    return names, "\n".join(lines) + "\n"


class BatchJudgments(scope._Judgments):
    """Extend the S03 control only for the single-premise N02 equality step."""

    def reason(self, step, goal, context):
        method = self.one(step, "reason")
        if method["form"] != "method" or method["value"] != "symmetry":
            return super().reason(step, goal, context)
        local = [value for key, value in context.facts.items()
                 if self.nodes[key]["kind"] == "binder" and self.nodes[key]["role"] == "premise"]
        scope.require(len(local) == 1, method, "proof.missing_equality")
        premise, = local
        scope.require(premise[0] == "=", method, "proof.expected_equality")
        scope.same(scope.prop("=", premise[3], premise[2]), goal, method)


def judgments(source):
    run = BatchJudgments(export(source, unit=UNIT))
    if run.graph["errors"]:
        raise ValueError("Invalid source graph")
    for node in run.nodes.values():
        if node["kind"] == "declaration":
            run.declaration(node, frozenset())
    if run.diagnostics or run.obligations:
        raise ValueError("Unresolved batch proof step")
    return [dict(name=r["name"], id=r["id"], state=r["state"],
                 dependencies=sorted(r["dependencies"])) for r in run.results.values()]


def check_compilation(report, source):
    if (report["revision"] != SOURCE or report["unit"] != UNIT or report["state"] != "pending"
            or report["verified"] is not False or report["diagnostics"]
            or any(report[key] is not None for key in ("baseline", "first", "second", "audit"))):
        raise ValueError("Invalid pre-kernel compilation")
    resolution = report["resolution"]
    names, expected = original()
    emitted = report["emission"]
    if (emitted["names"] != names or not resolution["complete"]
            or sha256(emitted["code"].encode()).hexdigest() != EMISSION):
        raise ValueError("Changed batch emission")
    lower = LoweringTests()
    lower.check_report(resolution, source, UNIT)
    if resolution["declarations"] != judgments(source):
        raise ValueError("Changed source judgments")
    DerivationTests().check_links(report)
    mapped = [n["id"] for n in resolution["mir"]["nodes"]
              if n["kind"] in ("declaration", "step", "branch", "reason")]
    if [o["id"] for o in emitted["origins"]] != mapped:
        raise ValueError("Incomplete emission origins")
    for row in emitted["origins"]:
        for key, data in (("source", source.encode()), ("generated", emitted["code"].encode())):
            a, b = row[key]
            if not (0 <= a < b <= len(data) and data[a:b].decode().strip()):
                raise ValueError("Bad emission span")
    return names, expected, emitted["code"]


def audit(names, expected, generated):
    with LeanWorker(timeout=600) as worker:
        baseline = reference(worker, expected, names)
        actual = reference(worker, generated, names)
        if (actual["unapproved"] != dict.fromkeys(names, [])
                or [d["name"] for d in actual["declarations"]] != names):
            raise ValueError("Unexpected batch inventory")
        ExplicitTests().compare_result(baseline, actual)


BINARY = cold.ROOT / "target/release/examples/batch_probe"


def validate(line, job, serial, expected=None):
    """Check every lookup independently. Compare compiler repeats to the audited warmup."""
    frame = json.loads(line, object_pairs_hook=unique)
    if (set(frame) != {"serial", "elapsedNs", "workload", "sourceSha256", "result"}
            or type(frame["serial"]) is not int or frame["serial"] != serial
            or job not in ("parse", "compile", "local") or frame["workload"] != job
            or frame["sourceSha256"] != (goals.SOURCES if job == "local" else SOURCE)
            or not positive(frame["elapsedNs"])):
        raise ValueError("Invalid compiler sample")
    result = frame["result"]
    canonical = json.dumps(result, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                           allow_nan=False).encode()
    identity = sha256(canonical).hexdigest()
    if job == "local":
        goals.validate_local(result, serial)
        if serial == 1 and identity != expected:
            raise ValueError("Lookup differs from the identical warmup")
    elif serial:
        if identity != expected:
            raise ValueError("Compiler result differs from the audited warmup")
    elif job == "parse":
        if set(result) != {"Ok"}:
            raise ValueError("Parser rejected the public document")
        ParserTests().check_report(result["Ok"], batch())
    else:
        audit(*check_compilation(result, batch()))
    return identity, frame["elapsedNs"]


def series(proc, group, job, output):
    expected = None
    observations = []
    with (output / "samples.jsonl").open("x") as log:
        for serial in range(job.samples + 1):
            path = output / f"{serial:03}.json"
            record = dict(serial=serial, warmup=not serial, checked=False)
            try:
                with path.open("xb") as raw, resident.peak_window(group, record):
                    record["transportNs"] = handshake.transmit(proc, b"next\n", time.monotonic_ns(), raw)
                record["rawSha256"] = digest(path)
                expected, elapsed = validate(path.read_bytes(), job.name, serial, expected)
                if elapsed > record["transportNs"] or proc.poll() is not None:
                    raise ValueError("Inconsistent timer or compiler exited during the series")
                record.update(resultSha256=expected, elapsedNs=elapsed, checked=True)
                if serial:
                    obs = Observation(job.name, serial - 1, (elapsed,), record["peakBytes"], True)
                    record.update(asdict(obs))
                    observations.append(obs)
            except BaseException as error:
                record["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                print(json.dumps(record, sort_keys=True), file=log, flush=True)
    return observations


def run(parent, output, workload):
    if workload not in ("parse", "compile", "local"):
        raise ValueError("Unknown compiler workload")
    job = next(job for job in PLAN if job.name == workload)
    output.mkdir()
    observed = cold.probe(parent)
    (output / "probe.json").write_text(json.dumps(observed, sort_keys=True) + "\n")
    if observed["obstacles"]:
        raise ValueError("Unqualified machine: " + ", ".join(observed["obstacles"]))
    cold.delegation(parent)
    commit = cold.clean_revision()
    local = workload == "local"
    source = goals.sources() if local else batch().encode()
    pin = goals.SOURCES if local else SOURCE
    if sha256(source).hexdigest() != pin:
        raise ValueError("Changed batch")
    (output / ("queries.json" if local else UNIT)).write_bytes(source)
    command = ["cargo", "build", "--offline", "--locked", "--release", "--example", "batch_probe",
               "--target-dir", "target"]
    subprocess.run(command, cwd=cold.ROOT, check=True)
    executable = digest(BINARY)
    environment = dict(workload=job.name, sourceSha256=pin, commit=commit, build=command,
                       hostSha256=executable, clock="Rust Instant", cache="one warmup, retained OS caches",
                       memory="per-fd cgroup v2 memory.peak reset plus lifetime tree peak")
    (output / "environment.json").write_text(json.dumps(environment, sort_keys=True) + "\n")

    def collect(proc, group, job, output):
        proc.stdin.write(source)
        proc.stdin.flush()
        return series(proc, group, job, output)

    observations = resident.capture([BINARY, job.name], "", parent, output, job, collect)
    if digest(BINARY) != executable or cold.clean_revision() != commit:
        raise ValueError("Compiler measurement inputs changed")
    cold.finish(output, observations, workload)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workload", choices=("parse", "compile", "local"), required=True)
    args = parser.parse_args()
    try:
        run(args.delegation, args.output, args.workload)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        raise SystemExit(str(failure))
    print("Public", args.workload, "observations collected")
