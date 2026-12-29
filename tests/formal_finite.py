"""Finite-family qualifications on the public 4.19 project."""

import subprocess

from tests.formal_functions import inspect, preview, recover
from tests.formal_proofs import summarize


LIBRARY = "Mathlib.Algebra.BigOperators.Fin"


def numeral(n):
    return ["OfNat.ofNat", ["nat", str(n)]]


def family(size):
    return ["forall", ["Fin", size], "Nat"]


def total(size, body):
    return ["Finset.sum", ["Finset.univ"], ["lambda", ["Fin", size], body]]


def endpoints(test, source, reference, expected, env, *, library=LIBRARY):
    rows = inspect(reference, expected, (), environment=env)
    initial = preview(source, library=library)
    test.assertEqual(initial["emission"]["names"], list(expected))
    for result in (initial, recover(initial["emission"], library=library)):
        test.assertEqual(result["mir"]["extensions"]["finiteFamilies"], 1)
        generated = inspect(result["emission"]["code"], expected, (), environment=env)
        for name in expected:
            test.assertEqual(summarize(generated[name]), summarize(rows[name]), name)
    return rows


def reject_changed(test, source, env, changes, *, library=LIBRARY):
    for old, new, reason in changes:
        with test.subTest(replacement=new):
            changed = source.replace(old, new, 1)
            test.assertNotEqual(changed, source)
            emitted = preview(changed, library=library)["emission"]
            # Exact replay lets one invocation check both identical programs.
            replay = recover(emitted, library=library)
            test.assertEqual(replay["emission"]["code"], emitted["code"])
            proc = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                                  text=True, input=emitted["code"], env=env,
                                  capture_output=True, timeout=180)
            test.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            test.assertIn("error:", proc.stdout)
            test.assertIn(reason, proc.stdout)
            print("  Lean rejected", repr(new), repr(reason))
