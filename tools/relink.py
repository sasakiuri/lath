"""Isolated Linux Lean relink study. Never install a modified worker or grant release credit."""

from hashlib import sha256
import datetime
import json
from pathlib import Path
import re
import subprocess
import tarfile

from tools import install


LOCK = install.ROOT / "docs/release/linux-relink.json"
GMP = Path("/usr/lib/x86_64-linux-gnu/libgmp.so.10")
GMP_HEADER = Path("/usr/include/x86_64-linux-gnu/gmp.h")
LEAN = "6caaee842e9495688c1567e78c0e68dbb96942aa"
MIMALLOC = "94036de6fe20bfd8a73d4a6d142fcf532ea604d9"
UV = "e9f29cb984231524e3931aa0ae2c5dae1a32884e"
UNITS = ("util/shell", "runtime/alloc", "runtime/interrupt", "runtime/io", "runtime/memory",
         "runtime/object", "runtime/stackinfo", "runtime/thread")
ARCHIVES = ("lib/lean/libInit.a", "lib/lean/libStd.a", "lib/lean/libLean.a",
            "lib/lean/libleancpp.a", "lib/lean/libleanrt.a", "lib/libuv.a",
            "lib/libc++.a", "lib/libc++abi.a", "lib/libunwind.a")
BOOT = ("bin/lean", "lib/lean/libInit_shared.so", "lib/lean/libleanshared_1.so")
INPUTS = (*ARCHIVES, *BOOT, "bin/clang", "bin/ld.lld", "lib/libgmp.a", "lib/libLLVM-15.so",
          "lib/libclang-cpp.so.15", "lib/lean/libleanshared.so")
# Fixed to the Lean source commit time, in UTC.
PROFILE = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "SOURCE_DATE_EPOCH": "1746069190"}


def fingerprint(files):
    return sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def selected(base, folders, *, headers=False):
    files = {}
    for folder in folders:
        for path in sorted((base / folder).rglob("*")):
            if path.is_symlink():
                raise ValueError("Unexpected source link")
            if path.is_file() and (not headers or path.suffix == ".h"):
                files[path.relative_to(base).as_posix()] = install.digest(path)
    return files


def sources(lean, mimalloc, libuv):
    core = selected(lean, ["src"], headers=True)
    for name in ("src/githash.h.in", *(f"src/{u}.cpp" for u in UNITS)):
        core[name] = install.digest(lean / name)
    return {"lean": (lean, core), "mimalloc": (mimalloc, selected(mimalloc, ["include", "src"])),
            "libuv": (libuv, selected(libuv, ["include"]))}


def inputs(toolchain, headers, trees):
    return dict(
        commits=dict(lean=LEAN, mimalloc=MIMALLOC, libuv=UV),
        sources={name: dict(files=len(files), sha256=fingerprint(files))
                 for name, (_, files) in trees.items()},
        tools={name: install.digest(toolchain / name) for name in INPUTS},
        leanHeaders=fingerprint(selected(toolchain, ["include"])),
        libcxxHeaders=install.digest(headers),
        system={str(path): install.digest(path) for path in (GMP, GMP_HEADER)},
    )


def require(actual, expected):
    if actual != expected:
        raise ValueError("Unexpected relink inputs")


def gmp_source(path):
    """Check the archived distribution identified by the upstream derivation."""
    pin = "5275bb04f4863a13516b2f39392ac5e272f5e1bb8057b18aec1c9b79d73d8fb2"
    if install.digest(path) != pin:
        raise ValueError("Changed GNU MP source")
    alphabet = "0123456789abcdfghijklmnpqrsvwxyz"
    number = int.from_bytes(bytes.fromhex(pin), "little")
    nix = "".join(alphabet[(number >> i) & 31] for i in range(255, -1, -5))
    if nix != "1clg7pbpk6qwxj5b2mw0pghzawp2qlm3jf9gdd8i6fl6yh2bnxaj":
        raise ValueError("Unexpected upstream source derivation")
    with tarfile.open(path, "r:bz2") as archive:
        terms = {}
        for name in ("README", "COPYING", "COPYING.LESSERv3", "COPYINGv2", "COPYINGv3"):
            with archive.extractfile("gmp-6.1.2/" + name) as file:
                terms[name] = sha256(file.read()).hexdigest()
    return dict(sha256=pin, nix=nix, files=terms)


def banner(data):
    # The provisioned Clang 15 ignores SOURCE_DATE_EPOCH. Only the temporary
    # copy of the build banner may change. Keep all compiler warnings active.
    stamp = datetime.datetime.fromtimestamp(int(PROFILE["SOURCE_DATE_EPOCH"]), datetime.UTC)
    month = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()[stamp.month-1]
    date = f"{month} {stamp.day:2} {stamp.year}"
    pattern = b", __DATE__, __TIME__);"
    if data.count(pattern) != 1:
        raise ValueError("Unrecognized allocator banner")
    edited = data.replace(pattern, f', "{date}", "{stamp:%H:%M:%S}");'.encode())
    if any(token in edited for token in (b"__DATE__", b"__TIME__", b"__TIMESTAMP__")):
        raise ValueError("Additional build time reference")
    return edited


def compile_objects(work, toolchain, headers, trees, log):
    for component, (base, files) in trees.items():
        for name, pin in files.items():
            install.copy(base / name, work / component / name, expected=pin)
    options = work / "mimalloc/src/options.c"
    options.write_bytes(banner(options.read_bytes()))
    print(json.dumps({"scratchBannerSourceSha256": install.digest(options)}), file=log, flush=True)
    template = (work / "lean/src/githash.h.in").read_text()
    (work / "githash.h").write_text(template.replace("@GIT_SHA1@", LEAN))
    run(["dpkg-deb", "-x", headers, "headers"], work, log)
    flags = [toolchain / "bin/clang", "-x", "c++", "-std=c++14", "-O2", "-DNDEBUG",
             "-DLEAN_BUILD_TYPE=RelinkStudy", "-DLEAN_EXPORTING", "-DLEAN_USE_GMP",
             "-DLEAN_MULTI_THREAD", "-DLEAN_AUTO_THREAD_FINALIZATION", "-DLEAN_MMAP",
             "-fPIC", "-ftls-model=initial-exec", "-fvisibility=hidden", "-fwrapv",
             "-fstack-clash-protection", "-nostdinc++", "-isystem", "headers/usr/lib/llvm-15/include/c++/v1",
             "-isystem", toolchain / "include/clang", "-I", toolchain / "include",
             "-I", "lean/src", "-I", ".", "-I", "libuv/include", "-I", "mimalloc/include"]
    objects = []
    for unit in UNITS:
        name = Path(unit).name + ".o"
        run([*flags, "-c", f"lean/src/{unit}.cpp", "-o", name], work, log)
        objects.append(name)
    run([*flags, "-Werror=date-time", "-DMI_SHARED_LIB", "-DMI_SHARED_LIB_EXPORT", "-DMI_WIN_NOREDIRECT",
         "-O3", "-c", "mimalloc/src/static.c", "-o", "mimalloc.o"], work, log)
    return sorted(objects + ["mimalloc.o"])


def run(command, cwd, log):
    print(json.dumps(list(map(str, command))), file=log, flush=True)
    result = subprocess.run(command, env=PROFILE, cwd=cwd, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=300)
    if result.returncode or result.stderr:
        print(result.stdout.decode(errors="replace"), result.stderr.decode(errors="replace"),
              file=log, flush=True)
        raise ValueError(f"Failed or noisy tool {command[0]}")
    return result.stdout.decode()


def link(work, toolchain, objects, mode, log):
    if mode not in ("static", "dynamic", "rebuilt"):
        raise ValueError("Unknown link control")
    base = work / mode
    for path in BOOT:
        install.copy(toolchain / path, base / path, executable=path.startswith("bin/"))
    library = base / "lib/lean/libleanshared.so"
    gmp = {"dynamic": GMP, "static": toolchain / "lib/libgmp.a",
           "rebuilt": work / "gmp-6.1.2/.libs/libgmp.a"}[mode]
    run([toolchain / "bin/clang", "-fuse-ld=lld", "-shared", "-Wl,-z,defs",
         "-Wl,-rpath,$ORIGIN/..:$ORIGIN", "-Wl,-u,initialize_Lean", "-o", library,
         *objects, "-Wl,--start-group", *(toolchain / f for f in ARCHIVES), "-Wl,--end-group",
         gmp, "-lpthread", "-ldl", "-lrt", "-lm"], work, log)
    dynamic = run(["readelf", "-d", library], work, log)
    needed = re.findall(r"\(NEEDED\).*?\[([^]]+)\]", dynamic)
    if needed != (["libgmp.so.10"] if mode == "dynamic" else []) + ["libm.so.6", "libc.so.6"]:
        raise ValueError("Unexpected ELF dependency")
    version = run([base / "bin/lean", "--version"], work, log).strip()
    if version != f"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit {LEAN[:12]}, RelinkStudy)":
        raise ValueError("Unexpected Lean loader or build")
    return dict(sha256=install.digest(library), needed=needed, version=version)
