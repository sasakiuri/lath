"""Build the pinned upstream GNU MP source for an isolated Linux relink study."""

from pathlib import Path
import json
import re
import subprocess
import tarfile

from tools import install, relink


M4 = "b2dd7bfca426712416e651bb5ff6dabe7d05e4caebbac61d714dbe261b31e4c3"
TOOLS = ("ar", "as", "dpkg-deb", "g++", "gcc", "ld", "make", "nm", "ranlib")
FLAGS = ("--enable-fat", "--enable-cxx", "--with-pic", "--enable-static", "--disable-shared")
LOCK = install.ROOT / "docs/release/linux-gmp.json"


def tools():
    return {name: install.digest(Path("/usr/bin") / name) for name in TOOLS}


def inventory(path, *, supplied):
    """Record each archive member and its defined external symbols with binding classes."""
    def inspect(argv):
        return subprocess.run([*argv, path.name], cwd=path.parent, env=relink.PROFILE,
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=60,
                              check=True, text=True)

    archive = inspect(["ar", "t"])
    names = archive.stdout.splitlines()
    if (archive.stderr or not names or len(set(names)) != len(names)
            or any(not re.fullmatch(r"[\w.+-]+\.o", name, re.ASCII) for name in names)):
        raise ValueError("Invalid GNU MP archive members")
    output = inspect(["nm", "-A", "-P", "-g", "--defined-only"])
    rows = {name: [] for name in names}
    for line in output.stdout.splitlines():
        prefix, symbol, kind, *_ = line.split()
        if (not prefix.startswith(path.name + "[") or not prefix.endswith("]:")
                or kind not in {"B", "C", "D", "R", "T"}):
            raise ValueError("Unrecognized GNU MP symbol")
        name = prefix[len(path.name)+1:-2]
        rows[name].append([symbol, kind])
    empty = sorted(f"nm: {name}: no symbols" for name, symbols in rows.items() if not symbols)
    # GCC 7 left no symbol table in these two members. The local compiler
    # supplies tables with no global definitions. Retain both empty members.
    if (empty != ["nm: mp_clz_tab.o: no symbols", "nm: repl-vsnprintf.o: no symbols"]
            or sorted(output.stderr.splitlines()) != (empty if supplied else [])):
        raise ValueError("Unexpected symbol tool diagnostics")
    return {name: sorted(symbols) for name, symbols in rows.items()}


def require_match(reference, rebuilt):
    if (len(reference) != 629 or sum(map(len, reference.values())) != 824
            or reference != rebuilt):
        raise ValueError("GNU MP member or symbol inventory mismatch")


def checked_tests(tree):
    passed = []
    for path in sorted(tree.rglob("*.trs")):
        results = [line for line in path.read_text().splitlines() if line.startswith(":test-result:")]
        overall = [line for line in path.read_text().splitlines() if line.startswith(":global-test-result:")]
        if results != [":test-result: PASS"] or overall != [":global-test-result: PASS"]:
            raise ValueError(f"Incomplete GNU MP test {path.name}")
        passed.append(path.relative_to(tree).as_posix())
    if not passed:
        raise ValueError("No GNU MP tests ran")
    return passed


def build(work, toolchain, source, m4, folder, log):
    lock = json.loads(LOCK.read_bytes())
    relink.require(tools(), lock["tools"])
    archive = work / "gmp.tar.bz2"
    install.copy(source, archive, expected=relink.gmp_source(source)["sha256"])
    install.copy(m4, work / "m4.deb", expected=M4)
    relink.run(["dpkg-deb", "-x", "m4.deb", "helpers"], work, log)
    helpers = work / "helpers/usr/bin"
    if sorted(p.name for p in helpers.iterdir()) != ["m4"] or install.digest(helpers / "m4") != lock["m4"]:
        raise ValueError("Unexpected macro processor")
    with tarfile.open(archive, "r:bz2") as package:
        members = package.getmembers()
        if any(not (m.isdir() or m.isreg()) or not Path(m.name).is_relative_to("gmp-6.1.2")
               or ".." in Path(m.name).parts for m in members):
            raise ValueError("Unexpected source archive layout")
        package.extractall(work, members=members, filter="data")
    source_tree = work / "gmp-6.1.2"
    env = dict(relink.PROFILE, PATH=f"{helpers}:/usr/bin:/bin",
               CFLAGS="-O2 -pedantic -fomit-frame-pointer -m64 -fcommon")
    print(json.dumps({"gmpEnvironment": env}), file=log, flush=True)
    commands = (("configure", ["./configure", *FLAGS]), ("compile", ["make", "-j2"]),
                ("check", ["make", "-j2", "check"]))
    for label, command in commands:
        print(json.dumps(command), file=log, flush=True)
        with (folder / f"gmp-{label}.log").open("xb") as report:
            subprocess.run(command, env=env, cwd=source_tree, stdin=subprocess.DEVNULL,
                           stdout=report, stderr=subprocess.STDOUT, timeout=900, check=True)
    passed = checked_tests(source_tree)
    (folder / "gmp-tests.json").write_text(json.dumps(passed, indent=2) + "\n")
    relink.require(relink.fingerprint(passed), lock["tests"])
    rebuilt = source_tree / ".libs/libgmp.a"
    supplied = toolchain / "lib/libgmp.a"
    reference = inventory(supplied, supplied=True)
    current = inventory(rebuilt, supplied=False)
    for name, record in (("supplied", reference), ("rebuilt", current)):
        (folder / f"gmp-{name}.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    require_match(reference, current)
    relink.require(tools(), lock["tools"])
    sha = install.digest(rebuilt)
    if sha == install.digest(supplied):
        raise ValueError("Expected a distinct source build")
    return rebuilt, dict(archiveSha256=sha, inventorySha256=relink.fingerprint(current),
                         tests=len(passed), headerSha256=install.digest(source_tree / "gmp.h"))
