"""Require the entire public A03 stream, differential oracle and fault controls."""

from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
TARGET = "target/qualification-incremental"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
POLICY = ["Classical.choice", "Quot.sound", "propext"]
SEED = 0x4C415448A03
OPERATIONS = (
    "left anchor right remove unknown moved hole axiom policy instance toolchain "
    "missing unbound resolved body types ambiguous qualified delete kernel"
).split()
EXPECTED = (
    "verified verified verified verified rejected rejected incomplete rejected rejected "
    "verified unavailable rejected rejected incomplete incomplete incomplete rejected "
    "incomplete rejected rejected"
).split()


def snapshots(round_id, n):
    """Generate the input inventory independently of the Rust snapshot builder."""
    keyword = "theorem" if n % 2 else "lemma"
    statement = f"{keyword} pick{n}\nlet P : Prop\nassume h : P\nassume k : P\nshow P\nproof\nby "
    left = statement + "h\nend\n"
    right = statement + "k\nend\n"
    keep = f"lemma keep{n}\nlet Q : Prop\nassume p : Q\nshow Q\nproof\nby p\nend"
    yield {"Main.lath": left}
    yield {"Main.lath": left, "Keep.lath": keep}
    yield {"Main.lath": right, "Keep.lath": keep}
    yield {"Main.lath": right}
    unknown = statement + "missing\nend\n"
    yield {"Main.lath": unknown}
    yield {"Main.lath": (f"-- α {n}\n" + unknown).replace("\n", "\r\n")}
    yield {"Main.lath": statement + "?open\nend\n"}
    for _ in range(2):
        yield {"Main.lath": f"axiom forbidden{n}\nshow ⊥\nend\n" + left}
    domain = "ℝ" if round_id in (0, 25) else "ℕ"
    term = "x * x" if round_id % 2 else "x + x"
    for _ in range(2):
        yield {"Main.lath": f"theorem self{n}\nlet x : {domain}\nshow {term} = {term}\nproof\nby reflexivity\nend"}

    files = {"Main.lath": f"import Bridge\ndefine result{n} : ℕ = shifted + 1",
             "Bridge.lath": "import Seed\ndefine shifted : ℕ = seed + 1"}
    yield files.copy()
    files["Seed.lath"] = f"define hidden : ℕ = {n}"
    yield files.copy()
    files["Seed.lath"] = f"define seed : ℕ = {n}"
    yield files.copy()
    files["Seed.lath"] += " + 1"
    yield files.copy()
    files = {key: text.replace("ℕ", "ℝ") for key, text in files.items()}
    yield files.copy()
    files["Other.lath"] = f"define seed : ℝ = {n}"
    files["Bridge.lath"] = "import Seed\nimport Other\ndefine shifted : ℝ = seed + 1"
    yield files.copy()
    files["Bridge.lath"] = files["Bridge.lath"].replace("= seed", "= Seed.seed")
    yield files.copy()
    del files["Seed.lath"]
    yield files
    yield {"Main.lath": f"theorem impossible{n}\nlet x, y : ℕ\nshow x = y\nproof\nby Lean Eq.refl x\nend"}


def expected_rows():
    random = SEED
    for i in range(50):
        random = (6364136223846793005 * random + 1442695040888963407) % 2**64
        n = 1000 + 50 * ((random >> 32) % 800_000) + i
        cases = zip(snapshots(i, n), OPERATIONS, EXPECTED, strict=True)
        for j, (sources, name, state) in enumerate(cases):
            policy = POLICY + ([f"forbidden{n}"] if name == "policy" else [])
            pin = TOOLCHAIN + ("-changed" if name == "toolchain" else "")
            record = ["Proofs", sources, 64, pin, policy, 1]
            raw = json.dumps(record, separators=(",", ":"), sort_keys=True, ensure_ascii=False)
            revision = sha256(raw.encode()).hexdigest()
            hits = int(name in {"anchor", "right", "remove"})
            yield f"edit {i * 20 + j} {n} {name} {state} {hits} {revision}"


def execute(args, timeout):
    """Keep Cargo and its test binary in a private process group for bounded cleanup."""
    with subprocess.Popen(args, cwd=ROOT, start_new_session=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
        try:
            stdout, stderr = proc.communicate(timeout=timeout)
        except BaseException as error:
            if proc.returncode is None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
            if isinstance(error, subprocess.TimeoutExpired):
                print("A03 partial stdout", error.stdout, file=sys.stderr)
                print("A03 partial stderr", error.stderr, file=sys.stderr)
            raise
        return subprocess.CompletedProcess(args, proc.returncode, stdout, stderr)


def run(target, names):
    # Integration tests also build the feature-enabled CLI. Never replace the public host.
    output = ROOT / TARGET / "release"
    if output.resolve() != output:
        raise ValueError("Aliased incremental build directory")
    result = execute(["cargo", "test", "--locked", "--offline", "--release", "--features",
                      "qualification", "--target-dir", TARGET, *target,
                      "--", "--test-threads=1", "--show-output",
                      "--exact", *names], timeout=900)
    lines = result.stdout.splitlines()
    if result.returncode or sorted(x for x in lines if x.startswith("test ") and " ... " in x) != sorted(
        f"test {name} ... ok" for name in names
    ):
        raise AssertionError(result.stderr + result.stdout)
    if f"{len(names)} passed; 0 failed; 0 ignored" not in result.stdout:
        raise AssertionError(result.stdout)
    return [line[4:] for line in lines if line.startswith("A03 ")]


class IncrementalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.transcript = None
        cls.attempted = False

    @classmethod
    def public_run(cls):
        # Share one outcome, including failure. A success-only cache retries on exceptions.
        if not cls.attempted:
            cls.attempted = True
            cls.transcript = run(["--test", "incremental"],
                                 ["serial_equivalence", "ticket_and_package_controls"])
        if cls.transcript is None:
            raise AssertionError("A03 shared transcript failed earlier in this suite")
        return cls.transcript

    def test_edits(self):
        expected = list(expected_rows())
        self.assertEqual(len(expected), 1000)
        self.assertEqual(len({line.split()[-1] for line in expected}), 1000)
        observed = [line for line in self.public_run() if line.startswith("edit ")]
        self.assertEqual(observed, expected)
        self.assertEqual(Counter(line.split()[4] for line in observed),
                         {"verified": 250, "incomplete": 250, "rejected": 450, "unavailable": 50})
        self.assertEqual(sum(int(line.split()[5]) for line in observed), 150)
        self.assertEqual([line for line in self.public_run() if line.startswith("total ")],
                         ["total 1000 250 250 450 50"])
        digest = sha256(("\n".join(observed) + "\n").encode()).hexdigest()
        self.assertEqual(digest, "f4e31fcf2f4167beacef9ca0e377b898f47c14b13c927fae065a70f1accbff25")
        print(f"A03 seed={SEED:x} edits=1000 reused=150 sha256={digest}")

    def test_project(self):
        self.assertEqual([line for line in self.public_run() if line.startswith("package ")],
                         ["package " + name for name in ("initial", "unchanged", "modified", "renewed", "deleted")])

    def test_tickets(self):
        expected = [
            "isolated_copy", "cancellation superseded revision replacement duplicate",
            "schema unavailable recover", "budget rejected recover", "policy rejected recover",
            "toolchain unavailable recover", "project rejected recover", "empty rejected recover",
            "syntax rejected recover", "cycle rejected recover", "project-switch",
            "budget-switch", "instance_switch", "changed_dependency", "paper", "linked_reuse deletion", "closed",
        ]
        self.assertEqual([line for line in self.public_run() if line.startswith("ticket ")],
                         ["ticket " + name for name in expected])

    def test_integrity(self):
        names = ["incremental::tests::" + suffix for suffix in (
            "binds_every_input", "protects_cached_evidence",
            "rejects_late_publication", "records_transitive_imports",
            "rejects_incomplete_kernel_evidence", "bounds_evidence_storage",
        )]
        names.append("packages::tests::edit_withdraws_a_failed_link_diagnostic")
        run(["--lib"], names)
