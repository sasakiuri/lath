"""Arithmetic boundaries on disposable public controls. No study or review evidence."""

from copy import deepcopy
from dataclasses import replace
from unittest import TestCase

from tests.test_evaluation_manifest import allocation, rows, token
from tests.test_performance import controls
from tools import trials as t


def index():
    return {r["id"]: r for r in rows()}


class TrialTests(TestCase):
    def test_a_denominators_and_rejection_categories(self):
        cases = index()
        generated = dict(substitutions=10000, malformed=10000, edits=1000,
                         documentedCoveragePercent=100, errors=0)
        controls = {}
        for key, case in cases.items():
            if case["pool"] not in ("fresh", "invalid", "meaning", "fault"):
                continue
            fresh = case["pool"] == "fresh"
            row = {k: case[k] for k in ("source", "proofOracle", "axiomOracle")}
            row.update(verified=fresh, unauthorizedWrite=False, diagnostics=token("diag"),
                       dependencies=token("deps"), evidence=token(key))
            if fresh:
                row.update(forward=True, reverse=True)
            else:
                row.update(category=case["category"], reason=case["label"])
            controls[key] = row
        pairs = {key: dict(directLean=token("a"), review=token("b"), pair=token(key),
                           mutation=token("c"), expected=token("d"), actual=token("d"))
                 for key in t.fixture_intake.required()}
        totals = t.correctness(cases, controls, generated, pairs)
        self.assertEqual(len(controls), 500)
        for counts in totals.values():
            self.assertEqual(counts, dict(fresh=20, invalid=20, meaning=40, fault=20))
        for pool, change in (("fresh", dict(reverse=False)), ("fresh", dict(forward=1)),
                             ("invalid", dict(reason=token("other"))), ("meaning", dict(category="parse")),
                             ("fault", dict(verified=True)), ("fault", dict(unauthorizedWrite=True))):
            key = next(k for k, v in cases.items() if v["pool"] == pool)
            with self.subTest(pool=pool), self.assertRaises(ValueError):
                t.correctness(cases, {**controls, key: dict(controls[key], **change)}, generated, pairs)
        with self.assertRaises(ValueError):
            t.correctness(cases, controls, dict(generated, errors=False), pairs)
        with self.assertRaises(ValueError):
            t.correctness(cases, controls, dict(generated, edits=999), pairs)
        pairs.popitem()
        with self.assertRaises(ValueError):
            t.correctness(cases, controls, generated, pairs)

    def test_conversion_and_completion_boundaries(self):
        cases = index()
        results = {}
        for pool, size, natural in (("fresh", 20, 17), ("mathlibSupported", 6, 4),
                                    ("mathlibBoundary", 4, 0)):
            keys = [k for k, v in cases.items() if v["pool"] == pool]
            for i, key in enumerate(keys):
                checked = pool != "mathlibBoundary"
                level = "natural" if i % size < natural else ("structured" if checked else "opaque")
                row = dict(level=level, checked=checked, recovered=True, evidence=token(key))
                if pool == "fresh":
                    row.update(steps=10, librarySteps=1, localSteps=2, masks=cases[key]["masks"],
                               workUnits=512, depth=8, modelCalls=0,
                               firstHits=[True, i % 20 < 14])
                results[key] = row
        result = t.conversions(cases, results)
        self.assertEqual(result["pooled"]["hits"], 170)
        self.assertEqual(result["pooled"]["mathlib.checked"], 30)
        for counts in [result["pooled"], *result["domains"].values()]:
            self.assertIn("mathlib.unsupported", counts)
            self.assertIn("fresh.opaque", counts)
            self.assertEqual(counts["mathlib.unsupported"], 0)
        self.assertEqual(result["pooled"]["mathlib.opaque"], 20)
        key = next(iter(results))
        for change in (dict(steps=0), dict(librarySteps=2), dict(firstHits=[True, False]),
                       dict(workUnits=513), dict(depth=7), dict(modelCalls=1),
                       dict(firstHits=[1, True]), dict(masks=token("new")), dict(level="structured")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                t.conversions(cases, {**results, key: dict(results[key], **change)})
        results[keys[-1]]["recovered"] = False
        with self.assertRaises(ValueError):
            t.conversions(cases, results)

    def test_anonymous_allocation_and_charged_time(self):
        # Boolean arrays exercise the reducer only. No identities or trial records are persisted.
        slots, cases = allocation()
        cases.update(index())
        author = dict(elapsedMs=600000, verified=True, tokens=1, checks=1, evidence=token("test"))
        papers = {k: dict(comparison=token(k), discrepancies=0)
                  for k, v in cases.items() if v["pool"] == "paper"}
        data = []
        for slot in slots:
            group = {}
            for kind, assignments in slot.items():
                group[kind] = []
                for row in assignments:
                    payload = (dict(rubric=[True] * 3, adjudication=token("control"))
                               if kind == "reading" else dict(author))
                    group[kind].append(dict(row, result=payload))
            data.append(group)
        report = t.cohort(cases, slots, data, papers)
        self.assertEqual(report["Lath"]["rubric"], [60] * 3)
        self.assertEqual(report["pairedMeanStandardError"], 0)
        for arm in t.ARMS:
            for summary in report[arm]["domains"].values():
                self.assertEqual(summary, {"count": 12, "rubric": [12] * 3})
            for activity in ("writing", "editing"):
                summary = report[arm][activity]
                self.assertEqual(summary["count"], 12)
                self.assertEqual(sum(r["count"] for r in summary["domains"].values()), 12)
                self.assertEqual(sorted(r["verified"] for r in summary["domains"].values()),
                                 [2, 2, 2, 3, 3])
        partial = deepcopy(data)
        partial[0]["editing"][0]["result"].update(verified=False, elapsedMs=90)
        editing = t.cohort(cases, slots, partial, papers)["Lath"]["editing"]
        self.assertEqual(editing["elapsedMs"], 11 * 600000 + 90)
        self.assertEqual(editing["chargedMs"], 11 * 600000 + 900000)
        self.assertEqual(editing["medianMs"], 600000)
        self.assertEqual(editing["verified"], 11)
        self.assertEqual(editing["records"][0]["elapsedMs"], 90)
        self.assertEqual(sum(r["chargedMs"] for r in editing["domains"].values()), editing["chargedMs"])
        for activity, limit in (("writing", 1800000), ("editing", 900000)):
            self.assertEqual(t.writing(dict(author, verified=False), activity)["chargedMs"], limit)
            with self.assertRaises(ValueError):
                t.writing(dict(author, elapsedMs=limit + 1), activity)
        with self.assertRaises(ValueError):
            t.cohort(cases, slots, data[:-1], papers)
        with self.assertRaises(ValueError):
            t.cohort(cases, slots, data, {})
        for kind in ("reading", "writing", "editing"):
            bad = deepcopy(data)
            for group in bad:
                for trial in group[kind]:
                    if trial["arm"] == "Lath":
                        if kind == "reading":
                            trial["result"]["rubric"][2] = False
                        else:
                            trial["result"]["verified"] = False
            with self.assertRaises(ValueError):
                t.cohort(cases, slots, bad, papers)
        data[0]["reading"].reverse()
        with self.assertRaisesRegex(ValueError, "Substituted"):
            t.cohort(cases, slots, data, papers)

    def test_agent_budgets_and_undefined_rate(self):
        row = dict(tokens=1000, checks=2, elapsedMs=300000, verified=True, unchanged=True,
                   evidence=token("input"))
        failed = dict(row, verified=False)
        self.assertTrue(t.attempts([failed, row])["solved"])
        for change in (dict(tokens=1001), dict(checks=4), dict(elapsedMs=300001)):
            outcome = t.attempts([failed, dict(row, **change)])
            self.assertFalse(outcome["solved"])
            self.assertEqual(outcome["charged"], 2000)
        for bad in ([], [row, row], [dict(row, unchanged=False)], [dict(row, tokens=True)]):
            with self.assertRaises(ValueError):
                t.attempts(bad)
        cases = index()
        results = {k: {"Lath": [dict(row, tokens=1250)], "Lean": [row]}
                   for k, v in cases.items() if v["pool"] in ("generation", "repair")}
        report = t.agents(cases, results)
        self.assertIsNone(report["Lath"]["spontaneousRepairRate"])
        for arm, tokens in (("Lean", 1000), ("Lath", 1250)):
            for pool in ("generation", "repair"):
                totals = report[arm]["totals"][pool]
                self.assertEqual((totals["count"], totals["tokens"]), (50, 50 * tokens))
                self.assertEqual((totals["checks"], totals["elapsedMs"]), (100, 15000000))
                for summary in report[arm]["domains"][pool].values():
                    self.assertEqual(summary["count"], 10)
                    self.assertEqual(summary["initialFailures"], 0)
                    self.assertIsNone(summary["spontaneousRepairRate"])
        for case in results.values():
            case["Lath"][0]["tokens"] += 1
        with self.assertRaisesRegex(ValueError, "ratio"):
            t.agents(cases, results)
        results.popitem()
        with self.assertRaises(ValueError):
            t.agents(cases, results)

    def test_agent_terminal_failures_keep_raw_costs_and_end_the_task(self):
        failed = dict(tokens=1, checks=1, elapsedMs=1, verified=False, unchanged=True,
                      evidence=token("trial"))
        for change in (dict(tokens=2000), dict(checks=5), dict(elapsedMs=600000), dict(tokens=2001)):
            with self.subTest(change=change):
                exhausted = dict(failed, **change)
                with self.assertRaisesRegex(ValueError, "exhaustion"):
                    t.attempts([exhausted, failed])
                result = t.attempts([exhausted])
                self.assertFalse(result["solved"])
                self.assertEqual(result["tokens"], exhausted["tokens"])
                self.assertEqual(result["charged"], 2000)
        success = dict(failed, verified=True)
        counts = t.agent_summary([t.attempts([success]), t.attempts([failed, success]),
                                  t.attempts([failed])])
        self.assertEqual((counts["initialFailures"], counts["spontaneousRepairRate"]), (2, 0.5))
        self.assertEqual((counts["tokens"], counts["charged"]), (4, 2003))

    def test_c_budgets_apply_to_each_platform(self):
        profiles = {"linux-x86_64": {}, "macos-arm64": {}}
        series = {k: list(controls()) for k in profiles}
        self.assertEqual(len(t.platforms(profiles, series)), 2)
        with self.assertRaises(ValueError):
            t.platforms(profiles, {"linux-x86_64": list(controls()) * 2})
        rows = series["macos-arm64"]
        rows[-1] = replace(rows[-1], peak_bytes=rows[-1].peak_bytes + 1)
        with self.assertRaisesRegex(ValueError, "macos-arm64"):
            t.platforms(profiles, series)
