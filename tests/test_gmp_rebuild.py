"""Verify fail-closed controls for the optional source relink experiment."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tools import gmp_rebuild as source, relink


class SourceStudyTests(unittest.TestCase):
    def test_complete_external_symbol_inventory(self):
        reference = {f"x{i}.o": [[f"ref{i}", "T"]] for i in range(629)}
        for i in range(195):
            reference[f"x{i}.o"].append([f"b{i}", "C"])
        source.require_match(reference, dict(reference))
        for new in ([], [["ref0", "T"], ["b0", "B"]], [["ref0", "T"], ["other", "C"]]):
            with self.assertRaises(ValueError):
                source.require_match(reference, {**reference, "x0.o": new})
        reference.pop("x0.o")
        with self.assertRaises(ValueError):
            source.require_match(reference, dict(reference))

    def test_capture_members_without_exported_symbols(self):
        from subprocess import CompletedProcess

        members = "mp_clz_tab.o\nrepl-vsnprintf.o\nrands.o\n"
        symbols = "libgmp.a[rands.o]: __gmp_rands C 20 20\n"
        warning = "nm: mp_clz_tab.o: no symbols\nnm: repl-vsnprintf.o: no symbols\n"

        def read(names, exports, err, supplied):
            records = [CompletedProcess([], 0, stdout=out, stderr=message)
                       for out, message in [(names, ""), (exports, err)]]
            with patch.object(source.subprocess, "run", side_effect=records):
                return source.inventory(Path("libgmp.a"), supplied=supplied)

        expected = {"rands.o": [["__gmp_rands", "C"]], "mp_clz_tab.o": [], "repl-vsnprintf.o": []}
        self.assertEqual(read(members, symbols, warning, True), expected)
        self.assertEqual(read(members, symbols, "", False), expected)
        for args in ((members, symbols, "", True), (members, symbols, warning, False),
                     (members, symbols, "unrecognized format", False),
                     (members * 2, symbols, "", False), ("../name.o\n", symbols, "", False),
                     (members, symbols.replace(" C ", " U "), "", False),
                     (members, symbols.replace("libgmp.a", "libother.a"), "", False)):
            with self.assertRaises(ValueError):
                read(*args)

    def test_upstream_checks_must_pass(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            path = root / "arithmetic.trs"
            with self.assertRaises(ValueError):
                source.checked_tests(root)
            valid = ":test-result: PASS\n:global-test-result: PASS\n"
            path.write_text(valid)
            self.assertEqual(source.checked_tests(root), ["arithmetic.trs"])
            for invalid in ("", valid * 2, valid.replace("PASS", "FAIL", 1),
                            valid.replace("PASS", "SKIP"), valid.replace(":global-test-result:", "")):
                path.write_text(invalid)
                with self.assertRaises(ValueError):
                    source.checked_tests(root)

    def test_unpinned_tool_or_macro_processor(self):
        pins = json.loads(source.LOCK.read_bytes())
        self.assertEqual(set(pins["tools"]), set(source.TOOLS))
        self.assertRegex(pins["tests"], "^[a-f0-9]{64}$")
        with TemporaryDirectory() as temp:
            root = Path(temp)
            bad = root / "bad"
            bad.write_bytes(b"unexpected")
            with patch.object(source, "tools", return_value={}), patch.object(relink, "run") as command:
                with self.assertRaisesRegex(ValueError, "inputs"):
                    source.build(root, root, bad, bad, root, None)
                command.assert_not_called()
            with patch.object(source, "tools", return_value=pins["tools"]), \
                    patch.object(relink, "gmp_source", return_value={"sha256": source.install.digest(bad)}), \
                    patch.object(relink, "run") as command:
                with self.assertRaisesRegex(ValueError, "artifact"):
                    source.build(root, root, bad, bad, root, None)
                command.assert_not_called()
