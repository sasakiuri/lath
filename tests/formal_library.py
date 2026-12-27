"""Cold-build native libraries and check even declarations outside the challenge closure."""

from collections import Counter

from tests.formal_audit import encode, proof_boundary
from tests.formal_candidate import Candidate, supporting_terms, wrong_step
from tests.formal_emission import compile_module, reference_library, scalar_proof, source_path, SOURCES
from tests.formal_inventory import changes, compare_inventory, DATA, exterior, inspect_library
from tests.formal_witnesses import alternatives
from tools.formal_declarations import inventories
from tools.formal_import import manuscript
from tools.formal_projects import digest, module_file, require


def check_generated(generated, reference, upstream, objects):
    """Verify every generated module and its local imports in the cold object inventory."""
    for module, receipt in generated.items():
        require(["Init", "Init", *receipt["imports"]] == reference["modules"][module]["imports"],
                f"Unexpected direct imports in {module}")
        for name in [module, *receipt["imports"]]:
            if name in reference["modules"]:
                require(name in objects and name in upstream, f"Missing object {name}")
                if name in generated:
                    require(objects[name] != upstream[name], f"Stale original object {name}")


def change_statement(source, claim, before, after):
    key = "\ntheorem " + claim + " as "
    require(source.count(key) == 1 and before != after, "Ambiguous target")
    start = source.index(key)
    end = source.index("\nproof", start)
    statement = source[start:end]
    require(statement.count(before) == 1, "Missing or ambiguous premise")
    return source[:start] + statement.replace(before, after) + source[end:]


def summarize(reference, report, methods):
    """Keep the per-name audit replayable without copying unchanged records."""
    entries = report.pop("declarations")
    report["comparisons"] = methods
    report["overrides"] = {n: r for n, r in entries.items() if r != reference["declarations"][n]}
    reconstructed = {**reference["declarations"], **report["overrides"]}
    require(reconstructed == entries, "Incomplete typed archive")
    report["declarationsSHA256"] = digest(encode(entries))
    return report


class LibraryCandidate(Candidate):
    @classmethod
    def stage_supplements(cls, generated, rendered):
        project = cls.project
        cls.library, cls.inventory_hash = reference_library(project)
        cls.scalar = scalar_proof(project)
        require(cls.scalar[0] in cls.modules and len(set(cls.modules)) == len(cls.modules),
                "Invalid replacement set")
        for module in cls.modules:
            name = module_file(module)
            path = source_path(project, module)
            source = path.read_text(encoding="utf-8")
            cls.sources[module] = source
            code, receipt = compile_module(project, module, source, cls.library, cls.scalar)
            require(name in cls.files and name not in generated and cls.files[name] != code,
                    "Missing replacement")
            generated[name] = code
            rendered[module] = dict(path=str(path.relative_to(SOURCES)), original=digest(cls.files[name]),
                                    **receipt)
            print("  generated", module, len(receipt["targets"]) + len(receipt["supplied"]), flush=True)

    def check_round_trips(self):
        """Recover from the new kernel objects without access to the original proof sources."""
        checked = []
        with (self.path / DATA[0]).open(encoding="utf-8") as stream:
            for group in inventories(stream, self.project.modules):
                module = group.module
                if module not in self.modules:
                    continue
                record = self.record["generated"][module]
                recovered = manuscript(group, supplied=record["supplied"])
                code, receipt = compile_module(self.project, module, recovered, self.library, self.scalar)
                require(code == (self.path / module_file(module)).read_bytes()
                        and receipt["emission"] == record["emission"],
                        f"Non-reversible explicit module {module}")
                record["roundTrip"] = dict(source=receipt["source"], emission=receipt["emission"])
                checked.append(module)
        require(tuple(checked) == self.modules, "Skipped explicit manuscript")

    def checked_helpers(self, owners, graph):
        # The earlier boundary cuts at the authored support. A new scalar
        # proof can also be called directly. Compare the exterior starting
        # at *all* project declarations, stopping at the exact witnesses.
        terms, _ = supporting_terms(self.project, self.baseline, owners, graph)
        boundary = proof_boundary(graph, self.project.targets, (*owners, self.scalar[1]["name"]))
        retained = self.record["retained"]
        report, all_edges = inspect_library(self.project, self.path, self.env, self.baseline,
                                            retained, self.log, self.output)
        require(report["graph"]["targetSHA256"] == self.record["audit"]["graphSHA256"],
                "Disagreeing challenge graph")
        self.check_round_trips()
        reference = self.library
        report["exterior"] = exterior(all_edges, report["declarations"],
                                      [*changes(self.project), *reference["evaluationCompanions"]])
        receipt, witnesses = alternatives(self.project, self.lean, self.record["generated"],
                                          self.scalar[1], reference["declarations"])
        methods = compare_inventory(reference, report, retained, witnesses)
        report.update(referenceSHA256=self.inventory_hash, alternatives=receipt)
        self.record["library"] = summarize(reference, report, methods)
        print("  checked", len(methods), "local declarations", dict(Counter(methods.values())), flush=True)
        return terms, boundary

    def check_library(self, retained, declarations):
        check_generated(self.record["generated"], self.library, self.baseline["objects"], self.artifacts)
        self.check_replacement(comparator=True)
        self.assertEqual(self.record["retained"], list(retained))
        self.assertEqual(self.record["comparator"]["targets"], self.project.targets)
        library = self.record["library"]
        self.assertEqual(sum(library["modules"][m]["count"] for m in self.modules), declarations)
        for name, record in library["modules"].items():
            self.assertEqual(record["inventorySHA256"],
                             self.baseline["audit"]["modules"][name]["inventorySHA256"])

    def reject_argument(self, module, claim, before, after, reason):
        source = change_statement(self.sources[module], claim, before, after)
        code, rec = compile_module(self.project, module, source, self.library, self.scalar)
        outcome = wrong_step(self.lean, code.decode(), "(kernel) " + reason)
        self.record.setdefault("mutations", []).append(
            dict(module=module, claim=claim, before=before, after=after, source=rec["source"], **outcome))
        print("  rejected", claim, reason, flush=True)
        return source
