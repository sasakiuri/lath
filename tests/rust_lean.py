"""Check the Rust-generated request in Lean and compare it with the Python path."""

import unittest

from benchmarks.syntax import rust
from lath.backend import WORKER_PROTOCOL, LeanWorker
from lath.verify import verify


class DefinitionIntegrationTests(unittest.TestCase):
    def test_identical_definition_types_bodies_and_axioms(self):
        with LeanWorker() as worker:
            for source in [
                "define bump(x : ℝ) = x + 1",
                "define squareOffset(t : ℝ) = (t + 1)^2",
                "define twiceReal(x : ℝ) = 2 * x",
            ]:
                with self.subTest(source=source):
                    request = rust("request", source.encode())
                    self.assertEqual(request["version"], WORKER_PROTOCOL)
                    actual = worker.request(request["method"], request["params"])
                    expected = verify(source, backend=worker)
                    self.assertTrue(expected["verified"])
                    self.assertEqual(actual["status"], "accepted")
                    for field in ("declarations", "axioms", "unapproved", "expansions"):
                        self.assertEqual(actual[field], expected["lean"][field])
