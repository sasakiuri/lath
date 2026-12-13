"""Run after cargo build --release --locked with python3 -m unittest tests.rust_differential."""

import json
import subprocess
import unittest

from benchmarks.syntax import ROOT, example_terms, generated_terms, rust
from lath.mir import syntax_expr
from lath.terms import expr


class ArithmeticDifferentialTests(unittest.TestCase):
    def check_batch(self, inputs: list[str], *, valid: bool):
        response = rust("batch", json.dumps(inputs, ensure_ascii=False).encode())
        self.assertEqual(response["version"], 1)
        self.assertEqual(len(response["results"]), len(inputs))
        for source, result in zip(inputs, response["results"], strict=True):
            with self.subTest(source=source[:100]):
                if valid:
                    reference = expr(source)
                    self.assertEqual(
                        result, {"expr": syntax_expr(reference), "text": str(reference)}
                    )
                else:
                    with self.assertRaises(ValueError):
                        expr(source)
                    self.assertEqual(set(result), {"error"})
                    error = result["error"]
                    self.assertTrue(error["message"])
                    offset = error["offset"]
                    self.assertIn(offset, range(len(source.encode()) + 1))
                    source.encode()[:offset].decode()  # a UTF-8 character boundary

    def test_harvested_terms(self):
        terms = list(example_terms())
        self.assertTrue(terms)
        self.check_batch(terms, valid=True)

    def test_seeded_terms_and_trailing_garbage(self):
        terms = list(generated_terms())
        self.check_batch(terms, valid=True)
        self.check_batch([text + " #" for text in terms], valid=False)

    def test_binding_power_and_canonicalization(self):
        self.check_batch(
            [
                "  x\t+02*y^2  ",
                "a+b+c",
                "a+(b+c)",
                "a×b·c",
                "(x^02)^2",
                "f (g (x + 1))",
                "f(x + y)^2",
                "(↑n : ℝ)",
                "(↑0 : ℝ)",
                "(↑(1 + 2 : ℕ) : ℝ)",
            ],
            valid=True,
        )

    def test_invalid_terms(self):
        self.check_batch(
            [
                "",
                "   ",
                "_",
                "x +",
                "(x",
                "x)",
                "x y z",
                "a / b",
                "x^3",
                "x^2^2",
                "x -- comment",
                "a\n",
                "b\r\n",
                "by sorry",
                "admit",
                "x\n#eval 1",
                "x× ?",
                "f \N{NO-BREAK SPACE} x",
                "↑n",
                "(↑n : ℕ)",
                "(↑n + 1 : ℝ)",
                "(↑(↑n : ℝ) : ℝ)",
                "(↑n : ℝ) + 1",
            ],
            valid=False,
        )

    def test_reference_limits(self):
        # Check node count separately from tree depth using a balanced sum.
        tree = "x"
        for _ in range(8):
            tree = f"({tree}+{tree})"
        self.check_batch(
            [tree, "x" * 4096, "x+" * 63 + "x", "(" * 64 + "x" + ")" * 64],
            valid=True,
        )
        self.check_batch(
            [
                tree + "+x",
                "x" * 4097,
                "x" * 4094 + "+1",  # exceeds 4096 only after pretty printing
                "x+" * 64 + "x",
                "(" * 65 + "x" + ")" * 65,
            ],
            valid=False,
        )


class LosslessSourceTests(unittest.TestCase):
    def test_contiguous_utf8_spans_rebuild_exact_input(self):
        examples = sorted((ROOT / "examples").rglob("*.lath"))
        inputs = [path.read_bytes() for path in examples]
        inputs.extend([b"", " -- math 🧮\r\n\t∀ x ∈ ℝ, x ≤ y -- note".encode()])
        for data in inputs:
            with self.subTest(data=data[:40]):
                response = rust("tokens", data)
                self.assertEqual(response["version"], 1)
                reconstructed = bytearray()
                for token in response["tokens"]:
                    self.assertEqual(set(token), {"kind", "start", "end"})
                    start, end = token["start"], token["end"]
                    self.assertEqual(start, len(reconstructed))
                    self.assertLess(start, end)
                    self.assertLessEqual(end, len(data))
                    data[start:end].decode()
                    reconstructed.extend(data[start:end])
                self.assertEqual(reconstructed, data)

    def test_hidden_line_break_is_not_part_of_a_comment(self):
        prefix = "-- ℝ".encode()
        with self.assertRaises(subprocess.CalledProcessError) as failure:
            rust("tokens", prefix + "\u2028theorem hidden".encode())
        self.assertEqual(failure.exception.returncode, 2)
        self.assertEqual(json.loads(failure.exception.stdout)["error"]["offset"], len(prefix))


class DefinitionDifferentialTests(unittest.TestCase):
    def test_ir_and_emitted_request(self):
        from lath.mir import export
        from lath.syntax import parse, render

        for text in [
            "define bump(x : ℝ) = x + 1",
            "define square(t : ℝ) = (t + 1)^2 -- comment\r\n",
            "define twice(y : ℝ) = 2 × y + 0\n",
        ]:
            with self.subTest(text=text):
                doc = parse(text)
                item = rust("definition", text.encode())
                self.assertFalse(item["verified"])
                self.assertEqual(item["declaration"], export(doc, text)["declarations"][0])
                req = rust("request", text.encode())
                self.assertEqual((req["version"], req["method"]), (2, "verify"))
                params = req["params"]
                self.assertEqual(params["names"], [doc.definitions[0].name])
                self.assertEqual(params["expand"], params["names"])
                bare = parse(text.partition("--")[0].strip())
                self.assertTrue(params["code"].startswith(render(bare, lean=True)))
                self.assertIn(":= rfl", params["code"])

    def test_rejects_beyond_the_migration_subset(self):
        for source in [
            "define bad(x : ℝ) = y",
            "define bad(x : ℝ) = 2",
            "define bad(x : ℝ) = unknown x",
            "define bad(x : ℝ) = (↑x : ℝ)",
            "define bad(x : ℝ) = x -- ok\n#eval 0",
            "define bad(x : ℝ) = x\naxiom bad : False",
        ]:
            with self.subTest(source=source), self.assertRaises(subprocess.CalledProcessError):
                rust("request", source.encode())
