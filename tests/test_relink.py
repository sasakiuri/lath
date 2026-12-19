"""Negative and integrity checks for the isolated relink study."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tests import relink_offline as study
from tools import relink


class RelinkTests(unittest.TestCase):
    def test_changed_input_or_unrecognized_link(self):
        pins = json.loads(relink.LOCK.read_bytes())
        self.assertEqual(set(pins["tools"]), set(relink.INPUTS))
        self.assertEqual(pins["commits"], dict(lean=relink.LEAN, mimalloc=relink.MIMALLOC,
                                               libuv=relink.UV))
        self.assertEqual(pins["tools"]["lib/libgmp.a"],
                         "7883a20369b35b0b3012c30a408c07ab03eab0dc912061a93d4caa809c91410c")
        relink.require(dict(pins), pins)
        for key in pins:
            with self.assertRaises(ValueError):
                relink.require({**pins, key: None}, pins)
        with patch.object(relink, "run") as command:
            with self.assertRaises(ValueError):
                relink.link(None, None, [], "install", None)
            command.assert_not_called()

    def test_source_pins_and_unsafe_links(self):
        with TemporaryDirectory() as temp:
            base = Path(temp)
            (base / "src").mkdir()
            source = base / "src/name.h"
            source.write_text("int x;\n")
            before = relink.fingerprint(relink.selected(base, ["src"]))
            source.write_text("int y;\n")
            self.assertNotEqual(before, relink.fingerprint(relink.selected(base, ["src"])))
            with self.assertRaisesRegex(ValueError, "GNU MP"):
                relink.gmp_source(source)
            (base / "src/alias.h").symlink_to(source)
            with self.assertRaisesRegex(ValueError, "source link"):
                relink.selected(base, ["src"])

    def test_expected_integer_and_altered_conclusion(self):
        hello, original, changed = map(json.loads, study.requests().splitlines())
        self.assertEqual(hello["method"], "capabilities")
        self.assertEqual((original["id"], changed["id"]), (2, 3))
        inputs, altered = original["params"], changed["params"]
        self.assertEqual(inputs["closure"], 1)
        self.assertEqual(inputs["names"], ["product_control"])
        self.assertIn(" = 121932631124828532111263526900 := by decide", inputs["code"])
        self.assertEqual(altered, dict(inputs, code=inputs["code"].replace("526900", "526901")))
        with self.assertRaises(ValueError):
            study.validate(b"{}\n")
        with self.assertRaises(ValueError):
            study.validate(study.requests())

    def test_stamp_only_the_expected_build_message(self):
        pattern = b"version(x, __DATE__, __TIME__);"
        self.assertEqual(relink.banner(pattern), b'version(x, "May  1 2025", "03:13:10");')
        for bad in (b"", pattern * 2, pattern + b" __TIME__", b"__TIMESTAMP__" + pattern):
            with self.assertRaises(ValueError):
                relink.banner(bad)
