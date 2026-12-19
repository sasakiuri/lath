"""Rehearse two isolated Lean links without changing any installed file."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from benchmarks.handshake import validate_backend
from lath.backend import checked_result
from tests.qualification_explicit import check_inventory
from tests.qualification_modules import unique
from tools import gmp_rebuild, install, relink


NAME = "product_control"


def requests():
    left, right = 12345678901234567890, 9876543210
    code = ("import Mathlib.Data.Real.Basic\n\n"
            f"theorem {NAME} :\n    ({left} : Nat) * {right} = ")
    frames = [dict(id=1, method="capabilities", params={}, version=2)]
    for delta in (0, 1):
        target = code + str(left * right + delta) + " := by decide\n"
        params = dict(names=[NAME], code=target, closure=1)
        frames.append(dict(id=2 + delta, version=2, method="verify", params=params))
    return b"".join((json.dumps(f) + "\n").encode() for f in frames)


def validate(raw):
    replies = [json.loads(line, object_pairs_hook=unique) for line in raw.splitlines()]
    if len(replies) != 3:
        raise ValueError("Missing worker responses")
    for i, frame in enumerate(replies, 1):
        if (set(frame) != {"version", "id", "result"} or type(frame["id"]) is not int
                or type(frame["version"]) is not int or frame["id"] != i or frame["version"] != 2):
            raise ValueError("Wrong worker envelope")
    hello, accepted, rejected = (frame["result"] for frame in replies)
    validate_backend(hello)
    base = {k: v for k, v in accepted.items() if k != "closure"}
    if (checked_result(base, [NAME], [], set()) is not base or base["status"] != "accepted"
            or base["diagnostics"] or base["auxiliaries"] or base["axioms"] != {NAME: []}
            or base["unapproved"] != {NAME: []}):
        raise ValueError("Missing unconditional arithmetic proof")
    inventory = {NAME: dict(axioms=[], dependencies=sorted(
        x["name"] for x in accepted["closure"] if x["name"] != NAME))}
    check_inventory(unittest.TestCase(), accepted, inventory)
    if (checked_result(rejected, [NAME], [], set()) is not rejected
            or rejected["status"] != "rejected" or not any(
                d["severity"] == "error" and "121932631124828532111263526901" in d["message"]
                and "is false" in d["message"] for d in rejected["diagnostics"])):
        raise ValueError("The changed arithmetic goal must be rejected")
    del hello["timingsNs"], accepted["timingsNs"]
    return relink.fingerprint(replies)


def check_runtime(runtime):
    for name in install.INPUTS:
        source, live = install.ROOT / name, runtime / name
        if live.resolve(strict=True) != live or install.digest(source) != install.digest(live):
            raise ValueError(f"Changed adapter input {name}")
    for line in (install.ROOT / install.PINS).read_text().splitlines():
        pin, name = line.split("  ", 1)
        live = runtime / name
        if live.resolve(strict=True) != live or install.digest(live) != pin:
            raise ValueError(f"Changed Lean runtime {name}")


def negative_controls(raw):
    for change in ("decl", "closure", "assumption", "reused", "trust", "false"):
        frames = [json.loads(line, object_pairs_hook=unique) for line in raw.splitlines()]
        accepted = frames[1]["result"]
        if change == "decl":
            accepted["declarations"] = []
        elif change == "closure":
            accepted["closure"].pop()
        elif change == "assumption":
            accepted["axioms"][NAME].append("False")
        elif change == "reused":
            frames[2]["id"] = 2
        elif change == "trust":
            frames[0]["result"]["trustLevel"] = 1
        else:
            frames[2]["result"] = accepted
        try:
            validate(b"".join((json.dumps(f) + "\n").encode() for f in frames))
        except (ValueError, AssertionError, KeyError):
            continue
        raise ValueError(f"Accepted invalid control {change}")


def worker(runtime, base, output, label, packets):
    lock = json.loads((runtime / "lake-manifest.json").read_bytes())
    paths = [runtime / ".lake/packages" / pkg["name"] / ".lake/build/lib/lean"
             for pkg in lock["packages"]]
    paths.extend((runtime / ".lake/build/lib/lean", runtime / "lib/lean"))
    env = {"LEAN_PATH": ":".join(map(str, paths)), "LEAN_SYSROOT": str(base), "PATH": str(base / "bin")}
    path = output / (label + ".jsonl")
    with path.open("xb") as out, path.with_suffix(".stderr").open("xb") as err:
        proc = subprocess.run([base / "bin/lean", "--run", "backends/lean/Main.lean"], cwd=runtime,
                              env=env, input=packets, stdout=out, stderr=err, timeout=600)
    if proc.returncode or path.with_suffix(".stderr").stat().st_size:
        raise ValueError("Unsuccessful or noisy Lean process")
    return validate(path.read_bytes())


def exercise(args):
    output = args.output.resolve()
    runtime = args.prefix.resolve(strict=True) / "lib/lath"
    toolchain = args.toolchain.resolve(strict=True)
    headers = args.headers.resolve(strict=True)
    pins = json.loads(relink.LOCK.read_bytes(), object_pairs_hook=unique)

    def verify_inputs():
        trees = relink.sources(args.lean, args.mimalloc, args.libuv)
        relink.require(relink.inputs(toolchain, headers, trees), pins)
        check_runtime(runtime)
        return trees

    trees = verify_inputs()
    source = relink.gmp_source(args.gmp)
    output.mkdir()
    packets = requests()
    (output / "requests.jsonl").write_bytes(packets)
    for name, (_, files) in trees.items():
        (output / f"{name}-sources.json").write_text(json.dumps(files, sort_keys=True, indent=2) + "\n")
    expected = worker(runtime, runtime, output, "original", packets)
    if expected != "8b562bdb6ab15af78a7abcb3d4573f925be1f6dc248ea26f3d5854721ef54ae5":
        raise ValueError("Changed public arithmetic control")
    negative_controls((output / "original.jsonl").read_bytes())
    print("Original worker", expected, "rejected all six altered reports", flush=True)
    baseline = None
    for number in (1, 2):
        folder = output / f"build-{number}"
        folder.mkdir()
        with TemporaryDirectory() as temp, (folder / "commands.log").open("x") as log:
            work = Path(temp)
            objects = relink.compile_objects(work, toolchain, headers, trees, log)
            results = dict(gmpSource=source, objects={o: install.digest(work / o) for o in objects},
                           worker=expected, environment=relink.PROFILE)
            modes = ["static", "dynamic"]
            if args.m4:
                archive, report = gmp_rebuild.build(work, toolchain, args.gmp, args.m4, folder, log)
                results["sourceBuild"] = report
                print("Compared source archive", report, flush=True)
                modes.append("rebuilt")
            for mode in modes:
                record = relink.link(work, toolchain, objects, mode, log)
                actual = worker(runtime, work / mode, folder, mode, packets)
                if actual != expected:
                    raise ValueError(f"{mode} worker evidence differs")
                results[mode] = record
                print("Matched", mode, record, flush=True)
            original = pins["tools"]["lib/lean/libleanshared.so"]
            if args.m4 and install.digest(archive) != report["archiveSha256"]:
                raise ValueError("GNU MP archive changed during the study")
            if len({original, *(results[mode]["sha256"] for mode in modes)}) != len(modes) + 1:
                raise ValueError("Indistinguishable link controls")
        (folder / "study.json").write_text(json.dumps(results, sort_keys=True, indent=2) + "\n")
        if baseline is not None and results != baseline:
            raise ValueError("Relink outputs differ between fresh builds")
        baseline = results
    verify_inputs()
    print("Matched all object and library hashes across two isolated builds.")
    print("Relink study only. No installation, redistribution approval or release verdict.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("toolchain", "prefix", "lean", "mimalloc", "libuv", "headers", "gmp", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--m4", type=Path, help="Pinned Debian m4 archive for a third, source-built control")
    exercise(parser.parse_args())
