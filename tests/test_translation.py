"""Reject wrong clock order, unreviewed sources and non-qualifying hosts."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import cold, translation, translation_build


class TranslationTests(unittest.TestCase):
    def test_phase_accounting(self):
        for job, labels in translation.ORDER.items():
            events = [[name, i * 10] for i, name in enumerate(labels)]
            self.assertEqual(translation.elapsed(job, events, 1000), 30 if job == "forward" else 10)
            for i in range(len(events)):
                with self.assertRaises(ValueError):
                    translation.elapsed(job, events[:i] + events[i+1:], 1000)
            for first in (True, 0.0, 1, -1):
                with self.assertRaises(ValueError):
                    translation.elapsed(job, [["start", first], *events[1:]], 1000)
            with self.assertRaises(ValueError):
                translation.elapsed(job, events, events[-1][1]-1)
            with self.assertRaises(ValueError):
                translation.elapsed(job, [*events, *events[1:]], 1000)
            events[-1][1] = events[-2][1]
            with self.assertRaises(ValueError):
                translation.elapsed(job, events, 1000)

    def test_only_clock_reads_inserted(self):
        for rel, (pin, marks) in translation_build.MARKS.items():
            original = (cold.ROOT / "crates/lath" / rel).read_bytes()
            changed = translation_build.insert(original, pin, marks)
            for name, _ in marks:
                line = f'    crate::translation_clock::mark("{name}");\n'.encode()
                self.assertEqual(changed.count(line), 1)
                changed = changed.replace(line, b"")
            self.assertEqual(changed, original)
            with self.assertRaises(ValueError):
                translation_build.insert(original + b" ", pin, marks)
            with self.assertRaises(ValueError):
                translation_build.insert(original, pin, [("early", "}")])
        for name in translation_build.PAIR:
            self.assertIn("x + 1", translation.source(name))

    def test_refuse_before_build_or_verification(self):
        with TemporaryDirectory() as temp, patch.object(cold, "probe", return_value={
                "obstacles": ["insufficient memory"]}), patch.object(translation_build, "build") as build, \
                patch.object(translation, "independent") as original:
            root = Path(temp)
            for job in translation.ORDER:
                with self.assertRaisesRegex(ValueError, "Unqualified"):
                    translation.run(root, root, root / job, job)
            build.assert_not_called()
            original.assert_not_called()
