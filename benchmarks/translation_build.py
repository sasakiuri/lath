"""Insert clock reads in a disposable copy. Never edit or install the measured compiler."""

from hashlib import sha256
import subprocess

from tools import rebuild
from tools.install import digest


PAIR = {"larger.lean": "311e8d706c49110e00d0ba3f1e792ea2966c356a0c06c973690ed72883ddc00e",
        "larger.lath": "196a9d50521560e18e10dbab6c6957d887dc85955808bc8c3da10d52f76cf558"}
MARKS = {
    "src/explicit/mod.rs": (
        "b5e5ed55258ba635709577923110892da62671ab2e28d9438e2ebc191d38de7a",
        (("baseline", "    let frozen = match Frozen::capture_audited(worker, source, unit) {"),
         ("emit", '    let emission = match emit(&record["resolution"]) {'),
         ("audit", '    let req = json!({"version":2,"method":"verify","params":{'),
         ("checked", '    record["state"] = json!("verified");'))),
    "src/conversion.rs": (
        "4b55377984f35a718d13b1ffcbfee31ccd7817ca26300c2d486da7387059d859",
        (("import", "    let mut imported = None;"),
         ("replay", '        report["replay"] = natural::verify(worker, &text, unit, budget, &mut checked);'))),
}


def insert(data, expected, marks):
    if sha256(data).hexdigest() != expected:
        raise ValueError("Review clock positions against the new source")
    for name, line in marks:
        anchor = b"\n" + line.encode() + b"\n"
        if data.count(anchor) != 1:
            raise ValueError(f"Ambiguous clock location {name}")
        data = data.replace(anchor, f'\n    crate::translation_clock::mark("{name}");'.encode() + anchor)
    return data


def instrument(root):
    compiler = root / "crates/lath"
    for name, pin in PAIR.items():
        if digest(root / "examples" / name) != pin:
            raise ValueError("Changed conversion input")
    hashes = {}
    for path, (pin, marks) in MARKS.items():
        file = compiler / path
        file.write_bytes(insert(file.read_bytes(), pin, marks))
        hashes[path] = digest(file)
    for name, path in (("translation_clock.rs", "src"), ("translation_probe.rs", "examples")):
        with (compiler / path / name).open("xb") as file:
            file.write((root / "benchmarks" / name).read_bytes())
        hashes[f"{path}/{name}"] = digest(compiler / path / name)
    with (compiler / "src/lib.rs").open("ab") as file:
        file.write(b"\npub mod translation_clock;\n")
    hashes["src/lib.rs"] = digest(compiler / "src/lib.rs")
    return hashes


def build(root, commit, prefix):
    rebuild.materialize(root, commit)
    hashes = instrument(root)
    runtime = prefix.resolve(strict=True) / "lib/lath"
    for path in ("backends/lean/Main.lean", "backends/lean/Search.lean", "lake-manifest.json",
                 "lean-toolchain"):
        if digest(root / path) != digest(runtime / path):
            raise ValueError("Changed Lean worker")
    (root / ".lake").symlink_to(runtime / ".lake", target_is_directory=True)
    command = ["cargo", "build", "--release", "--locked", "--offline", "--example",
               "translation_probe", "--target-dir", "target"]
    subprocess.run(command, cwd=root, check=True)
    executable = root / "target/release/examples/translation_probe"
    return executable, dict(build=command, instrumented=hashes, binarySha256=digest(executable))
