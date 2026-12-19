"""Public lookup in the installed Lean worker. Keep full audits outside the lookup clock."""

import argparse
from dataclasses import asdict
import json
from pathlib import Path
import subprocess
import time

from benchmarks import cold, goals, handshake, resident
from benchmarks.performance import PLAN, Observation, positive
from lath.backend import ALLOWED, checked_result
from tests.qualification_modules import unique
from tests.qualification_search import typed
from tools.install import digest


def launch(prefix):
    root = prefix.resolve(strict=True) / "lib/lath"
    manifest = (cold.ROOT / "lake-manifest.json").read_bytes()
    if (root / "lake-manifest.json").read_bytes() != manifest:
        raise ValueError("Changed package search path")
    packages = json.loads(manifest, object_pairs_hook=unique)["packages"]
    paths = [f".lake/packages/{p['name']}/.lake/build/lib/lean" for p in reversed(packages)]
    paths.append(".lake/build/lib/lean")
    return dict(args=[root / "bin/lean", "--run", "backends/lean/Main.lean"], cwd=root,
                env={"LEAN_SYSROOT": str(root), "LEAN_PATH": ":".join(paths)})


def packet(serial):
    if serial == -1:
        method, params = "capabilities", {}
    else:
        if goals.inventory() != goals.INVENTORY:
            raise ValueError("Unreviewed Lean input")
        method = "verify"
        params = dict(names=["query"], code=goals.query(serial).lean(), search=["query"], budget=32)
    return (json.dumps(dict(version=2, id=serial + 2, method=method, params=params),
                       ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def expected(q):
    """The explicit answer, definitional Nat alternatives and unresolved order lemmas."""
    if q.case.domain == "ℕ" and q.lemma in ("zero_add", "mul_one"):
        # n * 1 reduces to n.mul 0 + n and n + 0 reduces to n.
        a = q.case.applications[0].arguments["a"]
        zero = "0" if q.lemma == "zero_add" else f"({a}.mul 0)"
        yield "add_comm", f"add_comm {zero} {a}", []
        yield "mul_one", f"mul_one {a}", []
        yield "zero_add", f"zero_add {a}", []
    else:
        yield q.lemma, q.term, []
    if q.lemma in ("le_refl", "add_le_add"):
        lhs, rhs = q.case.goal.replace("(x * y)", "x * y").split(" ≤ ")
        yield "le_of_lt", None, [f"{lhs} < {rhs}"]
        yield "le_trans", None, [f"{lhs} ≤ ?b", f"?b ≤ {rhs}", q.case.domain]


def warnings(q):
    line = q.lean().splitlines()[1]
    used = " ".join((q.case.goal, *q.case.facts))
    for name in "xyzwABC":
        if name not in used:
            message = (f"unused variable `{name}`\n"
                       "note: this linter can be disabled with `set_option linter.unusedVariables false`")
            yield dict(severity="warning", message=message, line=2,
                       column=line.index(name, line.index("(")) + 1)


def check_search(q, search):
    domain = q.case.domain
    context = [dict(name=n, type=domain) for n in "xyzw"]
    context.extend(dict(name=n, type=f"Set {domain}") for n in "ABC")
    context.extend(dict(name=f"h{i}", type=fact.replace("(x * y)", "x * y"))
                   for i, fact in enumerate(q.case.facts))
    ids = {n: n for n in "xyzw"}
    if (search["status"] != "found" or search["context"] != context
            or typed(search["target"], domain, ids) != typed(q.case.goal, domain, ids)
            or search["work"] != 32 or search["budget"] != 32):
        raise ValueError("Changed Lean context, target or search budget")
    for candidate, (lemma, term, remaining) in zip(search["candidates"], expected(q), strict=True):
        if (candidate["lemma"] != lemma or candidate["term"] != term
                or candidate["type"] != goals.SIGNATURES[lemma]
                or candidate["metaChecked"] is not (term is not None)
                or candidate["remaining"] != remaining or candidate["verified"] is not False):
            raise ValueError("Changed Lean candidate or unresolved premises")


def validate(line, serial):
    frame = json.loads(line, object_pairs_hook=unique)
    if (set(frame) != {"version", "id", "result"} or type(frame["version"]) is not int
            or frame["version"] != 2 or type(frame["id"]) is not int or frame["id"] != serial + 2):
        raise ValueError("Invalid or stale worker frame")
    result = frame["result"]
    if serial == -1:
        return handshake.validate_backend(result)
    q = goals.query(serial)
    if (checked_result(result, ["query"], [], ALLOWED, search=["query"], budget=32) is not result
            or result["status"] != "accepted" or result["unapproved"] != {"query": []}
            or result["auxiliaries"] or q.lemma not in result["declarations"][0]["dependencies"]
            or result["diagnostics"] != list(warnings(q)) or not positive(result["timingsNs"]["search"])):
        raise ValueError("Missing audit, unexpected diagnostic or invalid Lean clock")
    check_search(q, result["search"]["query"])
    return result["timingsNs"]["search"]


def series(proc, group, job, output):
    observations = []
    with (output / "samples.jsonl").open("x") as log:
        for serial in range(-1, job.samples + 1):
            label = "capabilities" if serial == -1 else f"{serial:03}"
            row = dict(serial=serial, checked=False, warmup=serial == 0)
            try:
                request = packet(serial)
                path = output / f"{label}.request"
                with path.open("xb") as raw:
                    raw.write(request)
                row["requestSha256"] = digest(path)
                path = output / f"{label}.json"
                with path.open("xb") as raw, resident.peak_window(group, row):
                    row["transportNs"] = handshake.transmit(proc, request, time.monotonic_ns(), raw)
                row["responseSha256"] = digest(path)
                elapsed = validate(path.read_bytes(), serial)
                row["importsNs" if serial < 0 else "searchNs"] = elapsed
                if (serial >= 0 and elapsed > row["transportNs"]) or proc.poll() is not None:
                    raise ValueError("Inconsistent clock or missing worker")
                row["checked"] = True
                if serial > 0:
                    obs = Observation(job.name, serial - 1, (elapsed,), row["peakBytes"], True)
                    observations.append(obs)
                    row.update(asdict(obs))
            except BaseException as error:
                row["failure"] = f"{type(error).__name__}: {error}"
                raise
            finally:
                print(json.dumps(row, sort_keys=True), file=log, flush=True)
    return observations


def run(prefix, parent, output):
    job = next(job for job in PLAN if job.name == "semantic")
    host, pin, files, commit = cold.prepare(prefix, parent, output, job.name)
    worker = launch(prefix)
    observations = resident.capture(worker["args"], "", parent, output, job, series,
                                    cwd=worker["cwd"], env=worker["env"])
    if (digest(host) != pin or cold.clean_revision() != commit
            or cold.inventory(host.parent.parent) != files):
        raise ValueError("Semantic measurement inputs changed")
    cold.finish(output, observations, job.name)
    return observations


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prefix", type=Path)
    parser.add_argument("delegation", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        run(args.prefix, args.delegation, args.output)
    except (ValueError, OSError, subprocess.SubprocessError, AssertionError) as failure:
        raise SystemExit(str(failure))
    print("Public semantic observations collected")
