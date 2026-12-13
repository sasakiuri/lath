"""Vocabulary counts use parsed proof steps and explicit reconstruction."""

import unittest

from benchmarks.completion import imported_names, sources
from benchmarks.vocabulary import audit, run
from lath.check import naturalize
from lath.syntax import parse, render


def lean(text: str) -> str:
    return render(parse(text), lean=True)


class VocabularyMetricsTests(unittest.TestCase):
    def test_matched_corpora(self):
        report = run()
        historical = report["historical"]
        self.assertEqual(historical["steps"], 16)
        self.assertEqual(historical["reasons"]["leanTerms"], 10)
        self.assertEqual(historical["reasons"]["localNames"], 6)
        self.assertEqual(
            historical["legacyAbbreviations"],
            {"calc": 12, "case lt": 1, "case eq": 1, "case succ": 1, "by auto": 0},
        )
        for name, size in (("historical", 10), ("reprinted", 10), ("current", 5)):
            self.assertEqual(report[name]["reconstructedDocuments"], [size, size])
            self.assertEqual(report[name]["mismatches"], [])
        self.assertEqual(report["reprinted"]["steps"], historical["steps"])
        self.assertEqual(report["reprinted"]["reasons"]["natural"], 10)
        self.assertEqual(report["reprinted"]["reasons"]["localNames"], 6)
        for name in ("reprinted", "current"):
            self.assertFalse(any(report[name]["legacyAbbreviations"].values()))
            self.assertEqual(report[name]["reasons"]["leanTerms"], 0)
            self.assertEqual(report[name]["reasons"]["leanFallbacks"], 0)

    def test_count_keywords_only_in_their_grammar_positions(self):
        original = sources()[2].replace("hab", "succ").replace("hbc", "lt")
        text = original.replace("  calc\n", "  calculation  -- calc\n")
        text = "-- case lt left\n-- case eq right\n-- case succ n ih\n" + text
        text = text.replace("by succ", "by succ  -- by auto")
        text = text.replace("by lt", "by automatic reasoning  -- by Lean lt")
        report = audit([(text, lean(original))])
        self.assertEqual(report["reconstructedDocuments"], [1, 1])
        self.assertFalse(any(report["legacyAbbreviations"].values()))
        self.assertEqual(report["reasons"]["natural"], 1)
        self.assertEqual(report["reasons"]["localNames"], 1)
        self.assertEqual(report["reasons"]["leanFallbacks"], 0)

    def test_legacy_auto_descriptive_method_and_explicit_escape(self):
        original = sources()[0]
        methods = original.replace("by rfl", "by reflexivity").replace("by lt_", "by Lean lt_")
        legacy = original.replace("by rfl", "by auto")
        report = audit([(text, lean(original)) for text in (methods, legacy)])
        self.assertEqual(report["reconstructedDocuments"], [2, 2])
        self.assertEqual(report["legacyAbbreviations"]["by auto"], 1)
        self.assertEqual(report["reasons"]["natural"], 1)
        self.assertEqual(report["namedMethods"], {"reflexivity": 1})
        self.assertEqual(report["reasons"]["leanTerms"], 1)
        self.assertEqual(report["reasons"]["leanFallbacks"], 1)

    def test_import_exposes_an_alternate_witness_as_a_lean_fallback(self):
        text = sources()[-1].replace("  assume q", "  assume other : a < b\n  assume q")
        code = lean(text.replace("lt_trans p q", "lt_trans other q"))
        reprinted = render(naturalize(parse(code, lean=True)))
        report = audit([(reprinted, code)])
        self.assertEqual(report["reconstructedDocuments"], [1, 1])
        self.assertEqual(report["reasons"]["leanFallbacks"], 1)
        self.assertEqual(imported_names(code)["hiddenLemmaUses"], [0, 1])

    def test_a_different_proof_or_open_obligation_is_not_reconstruction(self):
        original = sources()[2].replace("  show a < c", "  assume direct : a < c\n  show a < c")
        changed = original.split("  calc")[0] + "  clearly a < c\nend\n"
        hole = original.replace("by hab", "by ?open")
        report = audit([(text, lean(original)) for text in (changed, hole)])
        self.assertEqual(report["reasons"]["unfinished"], 1)
        self.assertEqual(report["reconstructedDocuments"], [0, 2])
        self.assertEqual(report["mismatches"], [["strict_bound"], ["strict_bound"]])
