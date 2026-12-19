"""Unscored batch controls. Exercise the Rust boundary and the independent Lean oracle."""

import json
import subprocess
import unittest

from benchmarks import batch
from tests.qualification_explicit import compare_declaration


class BatchLiveTests(unittest.TestCase):
    def test_requests(self):
        source = batch.batch().encode()
        for job in ("parse", "compile"):
            command = [batch.BINARY, job]
            for bad in (source[:-1], b"x" + source[1:] + b"next\n", source, source + b"oops\n"):
                proc = subprocess.run(command, input=bad, capture_output=True, timeout=120)
                self.assertNotEqual(proc.returncode, 0)
                self.assertTrue(proc.stderr)
                self.assertFalse(proc.stdout)
            proc = subprocess.run(command, input=source + b"next\n" * 2,
                                  check=True, capture_output=True, timeout=120)
            self.assertFalse(proc.stderr)
            first, second = proc.stdout.splitlines()
            identity, _ = batch.validate(first, job, 0)
            self.assertEqual(batch.validate(second, job, 1, identity)[0], identity)
            print("Checked", job, "100 declarations, result SHA-256", identity, flush=True)
            mutant = json.loads(second)
            result = mutant["result"]
            if job == "parse":
                result["Ok"]["ast"].pop()
            else:
                result["emission"]["code"] = result["emission"]["code"].replace(
                    "Eq.symm", "Eq.refl", 1)
            with self.assertRaises(ValueError):
                batch.validate(json.dumps(mutant), job, 1, identity)

    def test_distinguish_proofs_of_the_same_claim(self):
        # These well-typed variants were observed during development.
        # Preserve strict-implicit binder information and exact proof dependencies.
        names, expected = batch.original()
        names = names[1:3]
        lines = expected.splitlines()
        original = "\n".join((lines[0], *lines[2:4])) + "\n"
        alternate = original.replace("fun ⦃z⦄ h", "fun z h").replace("(rfl : k = k)", "Eq.refl k")
        with batch.LeanWorker(timeout=600) as worker:
            left = batch.reference(worker, original, names)["declarations"]
            right = batch.reference(worker, alternate, names)["declarations"]
        self.assertEqual(len(left), 2)
        self.assertEqual(len(right), 2)
        for a, b in zip(left, right, strict=True):
            self.assertEqual(a["typeExpr"], b["typeExpr"])
            with self.assertRaises(AssertionError):
                compare_declaration(self, a, b)
        self.assertEqual(left[0]["dependencies"], right[0]["dependencies"])
        self.assertNotEqual(left[1]["dependencies"], right[1]["dependencies"])
        print("Refused altered binding and reflexivity dependency", flush=True)
