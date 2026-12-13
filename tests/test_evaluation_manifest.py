"""Public study controls only. No signer, reader data, scores or sealed material."""

import copy
import shutil
import unittest
from pathlib import Path
from unittest.mock import patch

from tools import evaluation_manifest as m


def token(value):
    return m.digest(str(value).encode())


def record(keys, label):
    return {key: token((label, key)) for key in keys}


def rows():
    """Opaque unit-test values for counting and equality checks only."""
    result = []
    fresh = []
    for pool, size in m.PER_DOMAIN.items():
        for d, domain in enumerate(m.DOMAINS):
            for j in range(size):
                i = size * d + j
                row = record(m.SEALED, (pool, i))
                row.update(domain=domain, pool=pool)
                if pool in m.MUTATIONS:
                    labels = m.MUTATIONS[pool].split()
                    row["category"] = labels[i % len(labels)]
                if pool == "fresh":
                    row["masks"] = token(("masks", i))
                    fresh.append(row)
                if pool == "invalid":
                    base = fresh[i]
                    row.update(base=base["id"], statement=base["statement"], family=base["family"])
                if pool.startswith("mathlib"):
                    row["declaration"] = token(("declaration", pool, i))
                result.append(row)
    return result


def allocation():
    index, slots = {}, []
    for i in range(12):
        slot = {}
        for pool, n in (("reading", 10), ("writing", 2), ("editing", 2)):
            trials = []
            for j in range(n):
                key = token((pool, i, j))
                domain = m.DOMAINS[(i + j) % 5] if pool == "reading" else m.DOMAINS[i % 5]
                index[key] = {"pool": pool, "domain": domain}
                trials.append({"id": key, "arm": ("Lath", "Lean")[(i + j) % 2]})
            slot[pool] = trials
        slots.append(slot)
    return slots, index


class ManifestTests(unittest.TestCase):
    def test_public_inventory_and_complete_strata(self):
        sources = m.public_sources()
        for name in ("examples/larger.lath", "benchmarks/fixtures/explicit/strict_bound.lath",
                     "pilot/lean/strict_bound/0", "grammar/claim/1", "judgment/capture/0",
                     "judgment/capture/1", "mathlib/Real.continuous_exp"):
            self.assertIn(token(name), sources)
        public = [dict(record(m.COMMON, key), id=key, source=src) for key, src in sources.items()]
        cases = rows()
        self.assertEqual(len(m.check_cases(public, cases, sources)), 660)
        for name in ("judgment/capture/0", "mathlib/Real.continuous_exp", "examples/larger.lath"):
            subset = [row for row in public if row["id"] != token(name)]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "public source"):
                m.check_cases(subset, cases, sources)
        with self.assertRaisesRegex(ValueError, "Duplicate public ID"):
            m.check_cases(public + public[:1], cases, sources)

    def test_published_search_and_method_inputs_cannot_be_scored(self):
        from tests.search_cases import goals
        from tools.qualify import POLICY, SUITES
        from tools.spec_catalog import METHODS, method_source

        self.assertFalse(set(m.POLICY) - set(POLICY) - set(m.CHECK_INPUTS))
        self.assertIn("tests/search_cases.py", SUITES["N01"].inputs)
        sources = m.public_sources()
        public = [dict(record(m.COMMON, key), id=key, source=src) for key, src in sources.items()]
        queries = [case.source() for case in goals()]
        self.assertEqual(len(queries), 50)
        for field, index, value in (
            ("source", 0, queries[0]),
            ("source", 0, method_source("reflexivity", reject=True)),
            ("declaration", 500, "Nat.zero_le"),
            ("declaration", 500, "NoMaxOrder.exists_gt"),
        ):
            cases = rows()
            cases[index][field] = token(value)
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "overlap"):
                m.check_cases(public, cases, sources)
        for i, query in enumerate(queries):
            self.assertEqual(sources[token(f"search/{i}")], token(query))
        for phrase in METHODS:
            for i in (0, 1):
                self.assertEqual(sources[token(f"method/{phrase}/{i}")],
                                 token(method_source(phrase, reject=bool(i))))
        for name in ("search/49", "mathlib/Nat.zero_le", "mathlib/add_comm", "method/reflexivity/0"):
            subset = [row for row in public if row["id"] != token(name)]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "public source"):
                m.check_cases(subset, rows(), sources)

    def test_exact_and_family_overlap_or_duplicate_variant(self):
        original = record(m.COMMON, "calibration")
        for field in (*m.COMMON, "proofOracle"):
            cases = rows()
            cases[0][field] = original.get(field, original["solution"])
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "overlap"):
                m.check_cases([original], cases, {})
        cases = rows()
        cases[105] = dict(cases[100], id=token("renumbered"))
        with self.assertRaisesRegex(ValueError, "Duplicate sealed source"):
            m.check_cases([], cases, {})
        cases = rows()
        cases[1]["family"] = cases[0]["family"]
        with self.assertRaisesRegex(ValueError, "Duplicate original"):
            m.check_cases([], cases, {})
        cases = rows()
        cases[500]["declaration"] = original["source"]
        with self.assertRaisesRegex(ValueError, "overlap"):
            m.check_cases([original], cases, {})

    def test_required_oracles_mutations_and_distribution(self):
        for change, reason in (
            (lambda c: c.pop(), "stratum"),
            (lambda c: c[0].pop("axiomOracle"), "fields"),
            (lambda c: c[0].update(proofOracle=""), "commitment"),
            (lambda c: c[0].update(review=m.digest(b"")), "commitment"),
            (lambda c: c[0].update(domain="analysis"), "stratum"),
            (lambda c: c[100].update(base=c[1]["id"]), "one invalid"),
            (lambda c: c[100].update(statement=token("altered")), "changed its task"),
            (lambda c: c[200].update(category="type"), "Unbalanced"),
            (lambda c: c[400].update(category="outage"), "Unbalanced"),
            (lambda c: c[501].update(declaration=c[500]["declaration"]), "Duplicate original"),
        ):
            cases = rows()
            change(cases)
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                m.check_cases([], cases, {})

    def test_allocation_reuse_counterbalancing_and_denominators(self):
        slots, index = allocation()
        m.check_schedule(slots, index)
        for change in (
            lambda s: s.pop(),
            lambda s: s[0]["reading"].pop(),
            lambda s: s[0]["reading"][1].update(id=s[0]["reading"][0]["id"]),
            lambda s: s[1]["editing"].reverse(),
            lambda s: s[1]["writing"][0].update(arm="Lath"),
            lambda s: s[0].update(name="forbidden"),
        ):
            broken = copy.deepcopy(slots)
            change(broken)
            with self.assertRaises(ValueError):
                m.check_schedule(broken, index)

    def test_policy_cutoffs_and_platform_cannot_drift(self):
        profile = dict(record(m.PROFILE, "machine"), cores=4, memoryGiB=32,
                       localSSD=True, fixedCpu=True, dedicated=True)
        # Purposely no case or schedule data. A valid prefix must still fail closed.
        prefix = dict(version=1, fixedAt="2020-01-01T00:00:00+00:00",
                      commissionedAt="2020-01-02T00:00:00+00:00", frozenAt="2020-01-03T00:00:00+00:00",
                      policy={p: m.file_hash(m.ROOT / p) for p in m.POLICY},
                      requirements=m.REQUIREMENTS, commitments=record(m.COMMITMENTS, "protocol"),
                      platforms={"linux-x86_64": profile}, public=[], cases=[], schedule=[])
        with self.assertRaisesRegex(ValueError, "public source"):
            m.validate(prefix)
        for change, reason in (
            (lambda d: d.update(version=True), "version"),
            (lambda d: d.update(frozenAt=d["fixedAt"]), "order"),
            (lambda d: d.update(frozenAt=d["commissionedAt"]), "order"),
            (lambda d: d["policy"].pop("docs/evaluation.md"), "Stale"),
            (lambda d: d["commitments"].pop("modelRevision"), "fields"),
            (lambda d: d["platforms"]["linux-x86_64"].update(memoryGiB=16), "runner"),
            (lambda d: d["requirements"]["A"].update(accept=99), "cutoffs"),
            (lambda d: d["requirements"]["B"].update(decisive=47), "cutoffs"),
            (lambda d: d["requirements"]["C"]["samplesAndP95ms"].update(coldCLI=[29, 6000]),
             "cutoffs"),
        ):
            broken = copy.deepcopy(prefix)
            change(broken)
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                m.validate(broken)

    def test_rfc8032_vector_and_tampering(self):
        # RFC 8032 section 7.1, TEST 2. Public one-byte message, no private key.
        key = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
        sig = bytes.fromhex(
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
            "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
        )
        openssl = shutil.which("openssl")
        self.assertIsNotNone(openssl, "OpenSSL 3 is required for the signature controls")
        m.check_signature(Path(openssl), key, b"r", sig)
        for data, signature in ((b"s", sig), (b"r", sig[:-1]), (b"r", bytes(64))):
            with self.assertRaisesRegex(ValueError, "signature"):
                m.check_signature(Path(openssl), key, data, signature)

    def test_no_unpinned_or_substituted_artifact(self):
        data = m.encode({"version": 1})
        trust = m.encode(dict(custodianKey=token("key"), manifestSha256=m.digest(data),
                              opensslSha256=token("unknown binary")))
        pin = m.digest(trust)
        with self.assertRaisesRegex(ValueError, "external"):
            m.verify(None)
        for key, content, reason in ((None, data, "pin"), (token("other"), data, "pin"),
                                     (pin, data + b" ", "manifest"), (pin, data, "verifier")):
            with self.assertRaisesRegex(ValueError, reason):
                m.authenticate(key, trust, content, bytes(64))
        with patch.object(shutil, "which", return_value=None), self.assertRaisesRegex(
            ValueError, "Missing OpenSSL"
        ):
            m.authenticate(pin, trust, data, bytes(64))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            m.canonical(b'{"version": 1, "version": 1}\n')

    def test_optional_packet_checks_committed_bytes(self):
        self.assertNotIn("tests.qualification_freeze", {s.module for s in m.qualify.SUITES.values()})
        self.assertIn("tests/qualification_freeze.py", m.CHECK_INPUTS)
        self.assertEqual([Path(p).name for p in m.PACKET],
                         ["trust.json", "manifest.json", "manifest.sig"])
        snapshot = {"inputs": {m.PACKET[0]: token("original")}}
        with patch.object(m.qualify, "source_snapshot", return_value=snapshot) as inspect, \
                patch.object(Path, "read_bytes", return_value=b"changed"), \
                self.assertRaisesRegex(ValueError, "Changed packet file"):
            m.verify(token("untrusted"))
        inspect.assert_called_once_with((*m.PACKET, *m.CHECK_INPUTS), executables=("openssl",))
