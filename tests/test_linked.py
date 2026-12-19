"""Unscored controls for the public linked project client."""

from dataclasses import replace
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from benchmarks import cold, linked, linked_build, linked_evidence as audit
from benchmarks import project_evidence as evidence, public_project
from tests import performance_linked as sample
from tools.install import digest


class LinkedTests(unittest.TestCase):
    def test_development_copy_preserves_production_text(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            compiler = root / "crates/lath"
            for name in (*linked_build.APPEND, *linked_build.ADDITIONS):
                path = compiler / name
                path.parent.mkdir(exist_ok=True, parents=True)
                if name in linked_build.APPEND:
                    path.write_bytes((cold.ROOT / "crates/lath" / name).read_bytes())
            (root / "benchmarks/linked").mkdir(parents=True)
            for src in (cold.ROOT / "benchmarks/linked").glob("*.rs"):
                (root / "benchmarks/linked" / src.name).write_bytes(src.read_bytes())
            hashes = linked_build.instrument(root)
            for name, (pin, extension) in linked_build.APPEND.items():
                production = cold.ROOT / "crates/lath" / name
                self.assertEqual(digest(production), pin)
                self.assertEqual((compiler / name).read_bytes(),
                                 production.read_bytes() + b"\n" + (root / "benchmarks/linked" / extension).read_bytes())
                self.assertEqual(digest(compiler / name), hashes[name])
            with self.assertRaisesRegex(ValueError, "Review"):
                linked_build.instrument(root)

    def test_affected_inventory_for_entire_public_series(self):
        modules = evidence.order()
        files = evidence.pinned()
        rows = evidence.catalog(files, modules)
        links = [dict(name=name, path=path, declarations=[dict(id=r.identifier)
                 for r in rows if r.path == path]) for name, path in modules]
        receipt = dict(complete=True, proofState="unchecked", verified=False,
                       modules=links, order=[u for u, _ in modules])
        head = dict(index=0, mode="resident", linked=receipt, elapsedNs=1, reused=[], invalidated=[])
        self.assertEqual(audit.header(head, "resident", 0, rows, modules, set()), set())
        for job, target, count in (("leaf", 19, 20), ("dependency", 10, 200)):
            path, alternate = public_project.edit(job, 0)
            edited = evidence.catalog({**files, path: alternate}, modules, changed=target)
            changed = {row.path for i, row in enumerate(rows)
                       if evidence.projection(rows, i) != evidence.projection(edited, i)}
            self.assertEqual(changed, {f"M{i}.lath" for i in range(target, 20)})
            rejected = [r.identifier for r in rows if r.path in changed]
            reused = [r.identifier for r in rows if r.path not in changed]
            self.assertEqual(len(rejected), count)
            for n in range(1, 101):
                self.assertEqual(public_project.edit(job, n - 1),
                                 (path, alternate if n % 2 else files[path]))
                frame = dict(head, index=n, reused=reused, invalidated=rejected)
                self.assertEqual(audit.header(frame, "resident", n, rows, modules, changed), set(reused))
            for edit in [dict(index=True), dict(elapsedNs=False), dict(invalidated=rejected[1:]),
                         dict(reused=reused + [rejected[0]]), dict(mode="serial"),
                         dict(linked=dict(receipt, verified=True)), dict(linked=dict(receipt, modules=links[1:]))]:
                with self.assertRaises(ValueError):
                    audit.header(dict(frame, **edit), "resident", 100, rows, modules, changed)
            with self.assertRaises(ValueError):
                audit.header(dict(frame, index=0, mode="serial"), "serial", 0, rows, modules, set())

    def test_only_four_volatile_exchanges(self):
        def frame(i):
            return dict(request=dict(id=i, params={"names": ["root"]}),
                        result=dict(timingsNs=dict(elaboration=i, search=0, audit=i),
                                    declarations=[{"bodyExpr": {"root": 2}}]))

        def example(i):
            return dict(proof=dict(baseline=dict(original=frame(i), resolved=frame(i+1)),
                                   first=frame(i+2), second=frame(i+3), completion=dict(id=i)))

        left, right = example(1), example(10)
        self.assertEqual(audit.normalize(left, 0), 4)
        self.assertEqual(audit.normalize(right, 0), 13)
        self.assertNotEqual(left, right)
        right["proof"]["completion"]["id"] = 1
        self.assertEqual(left, right)
        right["proof"]["second"]["result"]["declarations"][0]["bodyExpr"]["root"] = 1
        self.assertNotEqual(left, right)
        for bad in [dict(audit=-1), dict(imports=1), dict(search=True), dict(search=2**64)]:
            invalid = example(1)
            invalid["proof"]["second"]["result"]["timingsNs"].update(bad)
            with self.assertRaises(ValueError):
                audit.normalize(invalid, 0)
        invalid = example(10)
        invalid["proof"]["first"]["request"]["id"] = 11
        with self.assertRaises(ValueError):
            audit.normalize(invalid, 0)
        with self.assertRaises(ValueError):
            audit.normalize(example(10), 10)

    def test_serial_must_be_fresh_and_equivalent(self):
        current = audit.State({"snapshot": "A"}, 3, 10, {"x": "1", "y": "2"}, "same")
        fresh = replace(current, last=9, receipts={"x": "3", "y": "4"})
        audit.compare(current, fresh)
        for changed in [dict(semantic="other"), dict(last=10), dict(linked={"snapshot": "B"}),
                        dict(receipts={"x": "3"}), dict(receipts={"x": "1", "y": "4"})]:
            with self.assertRaises(ValueError):
                audit.compare(current, replace(fresh, **changed))

    def test_small_cross_module_reference(self):
        files = {p: sample.manuscript(i) for i, (_, p) in enumerate(sample.MODULES)}
        rows = sample.catalog(files, set())
        self.assertEqual([r.closure for r in rows], [(), (0,), (0, 1), (0,)])
        self.assertIn("by LathPaper0XDecl1", evidence.projection(rows, 2)["source"])
        self.assertIn("LathPaper0XDecl1", rows[2].original)
        with TemporaryDirectory() as temp:
            root = Path(temp)
            for name, contents in files.items():
                (root / name).write_text(contents)
            before = linked.snapshot(root)
            after = linked.update(root, before, files, "M1.lath", sample.manuscript(1, True))
            self.assertNotEqual(before, after)
            with self.assertRaises(ValueError):
                linked.update(root, before, files, "M1.lath", sample.manuscript(1))
            with self.assertRaises(ValueError):
                linked.update(root, after, files, "M1.lath", sample.manuscript(1, True))

    def test_unqualified_machine_cannot_start(self):
        for job in ("leaf", "dependency"):
            with TemporaryDirectory() as temp, patch.object(cold, "probe", return_value={"obstacles": ["RAM"]}), \
                    patch.object(linked, "inputs") as fixture, patch.object(linked_build, "build") as compiler:
                root = Path(temp)
                with self.assertRaisesRegex(ValueError, "RAM"):
                    linked.run(root, root, root / job, job)
                fixture.assert_not_called()
                compiler.assert_not_called()
                self.assertEqual(json.loads((root / job / "probe.json").read_bytes()), {"obstacles": ["RAM"]})
