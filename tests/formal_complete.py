"""Two isolated, source-only reproductions of one complete formal project."""

from pathlib import Path

from tests.formal_audit import encode
from tests.formal_emission import compile_module
from tests.formal_library import LibraryCandidate, check_generated
from tests.formal_reference import file_hash, workspace
from tools.formal_projects import digest, module_file, require


def clean_root(path, packages, project, files, rendered):
    """Bind the on-disk tree to the reviewed inputs and the fresh emitter receipts."""
    modules = set(project.modules) - set(project.interfaces)
    require(rendered.keys() == modules, "Incomplete replacement roster")
    expected = {name: digest(data) for name, data in files.items()}
    originals = {expected[module_file(m)] for m in modules}
    for module, receipt in rendered.items():
        name = module_file(module)
        require(receipt["original"] == expected[name] and receipt["emission"] not in originals,
                f"Original implementation {module}")
        require(project.challenge not in receipt["imports"], "Challenge dependency")
        expected[name] = receipt["emission"]

    link = path / ".lake/packages"
    require(link.is_symlink() and link.resolve(strict=True) == packages, "Foreign package path")
    folders = {path / ".lake"}
    for name in files:
        folders.update(path / p for p in Path(name).parents)
    seen = {}
    for item in path.rglob("*"):
        if item == link:
            continue
        name = item.relative_to(path).as_posix()
        require(not item.is_symlink(), f"Linked project input {name}")
        require(item.suffix not in (".olean", ".ilean") and name != ".lake/build",
                f"Stale object or build directory {name}")
        if item.is_dir():
            require(item in folders, f"Unexpected directory {name}")
            continue
        require(name in expected and item.is_file() and item.stat().st_nlink == 1,
                f"Unexpected project input {name}")
        seen[name] = file_hash(item)
        require(seen[name] == expected[name], f"Changed project input {name}")
    require(seen == expected, "Missing project input")
    return dict(files=seen, generated=sorted(modules), retained=list(project.interfaces))


def checked_result(record):
    """Exclude scheduling, console logs and deliberately different controls."""
    fields = ("version", "task", "lath", "upstream", "lock", "allowedAxioms", "reference",
              "baseline", "staging", "generated", "retained", "audit", "library", "comparator",
              "boundary", "originalHelpers", "objects")
    result = {field: record[field] for field in fields}
    result["built"] = sorted(record["built"])
    result["inspections"] = [{k: v for k, v in cmd.items() if k != "logSHA256"}
                             for cmd in record["commands"]]
    return result


def compare_runs(first, second):
    left, right = checked_result(first), checked_result(second)
    for name in left:
        require(encode(left[name]) == encode(right[name]), f"Different clean builds for {name}")
    return digest(encode(left))


class CompleteCandidate(LibraryCandidate):
    first = None

    @classmethod
    def check_workspace(cls, generated, rendered):
        if cls.first is not None:
            previous = cls.first.path
            require(previous != cls.path and not previous.exists(), "Reused first build root")
        cls.staging = clean_root(cls.path, cls.packages, cls.project, cls.files, rendered)
        print("  clean root", len(generated), "freshly generated modules", flush=True)

    def check_complete(self, count):
        self.check_library(self.project.interfaces, count)
        self.check_imports()
        self.record["staging"] = self.staging
        self.assertCountEqual(self.record["built"], self.project.import_roots)
        self.assertEqual(self.record["objects"].keys(), set(self.project.import_roots))
        project = self.project
        modules = self.record["library"]["modules"]
        self.assertEqual(modules.keys(), set(project.modules))
        for module in project.modules:
            self.assertNotIn(project.challenge, modules[module]["imports"])
        self.assertEqual(len(self.record["library"]["comparisons"]),
                         sum(m["count"] for m in modules.values()))
        if self.first is not None:
            agreed = compare_runs(self.first.record, self.record)
            self.record["reproducedSHA256"] = agreed
            print("  two independent builds agree", agreed, flush=True)

    def candidate_files(self):
        files = self.files.copy()
        for module in self.record["generated"]:
            name = module_file(module)
            files[name] = (self.path / name).read_bytes()
        return files

    def remove_theorem(self, module, theorem):
        source = self.sources[module]
        heading = "\ntheorem " + theorem + " as "
        self.assertEqual(source.count(heading), 1)
        start = source.index(heading)
        end = source.index("\nend\n", start) + len("\nend")
        return source[:start] + source[end:]

    def reject_missing(self, module, theorem):
        changed = self.remove_theorem(module, theorem)
        with self.assertRaisesRegex(ValueError, "Wrong declaration roster"):
            compile_module(self.project, module, changed, self.library, self.scalar)
        self.record.setdefault("mutations", []).append(
            dict(module=module, removed=theorem, source=digest(changed.encode()),
                 rejected="Wrong declaration roster"))

    def reject_stale(self, module):
        name = module_file(module)
        generated = self.record["generated"]
        with workspace(self.candidate_files(), self.packages) as path:
            self.assertEqual(clean_root(path, self.packages, self.project, self.files, generated),
                             self.staging)
            # Even an otherwise correct object from the preceding build
            # invalidates a source-only start.
            obj = Path(name).with_suffix(".olean")
            (path / obj).write_bytes((self.path / ".lake/build/lib/lean" / obj).read_bytes())
            with self.assertRaisesRegex(ValueError, "Stale object"):
                clean_root(path, self.packages, self.project, self.files, generated)
        original = self.baseline["objects"]
        with self.assertRaisesRegex(ValueError, "Stale original object"):
            check_generated(generated, self.library, original, {**self.artifacts, module: original[module]})
        self.record.setdefault("mutations", []).append(
            dict(module=module, priorObject=self.artifacts[module], original=original[module],
                 rejected=["Stale object", "Stale original object"]))

    def reject_hidden(self, port):
        source = self.sources[port.module]
        changed = source.replace("import ", "import Hidden\nimport ", 1)
        with self.assertRaisesRegex(ValueError, "Forbidden import"):
            port.emit(changed)
        generated = self.record["generated"]
        data = self.candidate_files()
        data["Hidden.lean"] = self.files[module_file(port.module)]
        with workspace(data, self.packages) as path:
            with self.assertRaisesRegex(ValueError, "Unexpected project input Hidden"):
                clean_root(path, self.packages, self.project, self.files, generated)
        self.record.setdefault("mutations", []).append(
            dict(module=port.module, source=digest(changed.encode()), hidden=digest(data["Hidden.lean"]),
                 rejected=["Forbidden import", "Unexpected project input"]))
