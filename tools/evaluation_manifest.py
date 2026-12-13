"""Check an optional public study packet without resolving any sealed object."""

import json
import re
import shutil
import subprocess
import tomllib
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory

from tools import qualify
from tools.qualify import ROOT, digest, encode, file_hash

PACKET = (
    "docs/milestones/freeze/trust.json",
    "docs/milestones/freeze/manifest.json",
    "docs/milestones/freeze/manifest.sig",
)
POLICY = (
    "docs/evaluation.md", "docs/release/v1.0.0.md", "docs/mathlib-sample.md",
    "docs/specification/grammar.toml", "docs/specification/judgments.toml",
    "docs/specification/theorem-index.json", "backends/lean/Search.lean",
    "tools/spec_catalog.py", "tests/search_cases.py",
    "lean-toolchain", "lake-manifest.json",
    "rust-toolchain.toml", "Cargo.lock",
)
CHECK_INPUTS = (
    "tools/evaluation_manifest.py", "docs/milestones/custody.md",
    "tests/qualification_freeze.py", "tests/test_evaluation_manifest.py",
    *(path for path in POLICY if path not in qualify.POLICY),
)
DOMAINS = ("logic", "setTheory", "numberTheory", "algebra", "analysis")
PER_DOMAIN = {
    "fresh": 20, "invalid": 20, "meaning": 40, "fault": 20,
    "mathlibSupported": 6, "mathlibBoundary": 4, "paper": 2, "generation": 10, "repair": 10,
}
MUTATIONS = {
    "invalid": "wrongPremise branchLeak witnessEscape admission unfinishedDependency",
    "meaning": "premise conclusion binderOrder type body scope cast implicit instance dependency",
    "fault": "extraAxiom hiddenAdmission missingDeclaration malformedGraph staleCache outage "
             "timeout cancellation contamination staleEdit",
}
# Every number is exact. Use integers throughout, including milliseconds and percentages.
REQUIREMENTS = {
    "A": {
        "accept": 100, "preserveEachDirection": 100, "rejectInvalid": 100,
        "detectMeaning": 200, "categorizeFaults": 100, "verifiedFaults": 0,
        "substitutions": 10000, "malformed": 10000, "edits": 1000,
        "documentedCoveragePercent": 100, "allowedErrors": 0,
    },
    "B": {
        "checkedFresh": 100, "checkedMathlib": 30, "naturalFresh": 85, "naturalMathlib": 20,
        "naturalMathlibPerDomain": 2, "maxLibraryPercent": 10, "fallbackRecoveryPercent": 100,
        "masksPerPair": 2, "workUnits": 512, "depth": 8, "firstHits": 170, "hitsPerDomain": 30,
        "primaryReaders": 12, "readingsPerLanguage": 60, "rubricPoints": 153, "decisive": 48,
        "paperDiscrepancies": 0, "writeMinutes": 30, "repairMinutes": 15,
        "writeMedianMinutes": 20, "repairMedianMinutes": 10, "verifiedPerActivity": 9,
        "agentFirst": 35, "agentGeneration": 40, "agentRepair": 40, "changedClaims": 0,
        "maxMedianTokenPercent": 125, "tokens": 2000, "tokenizer": "o200k_base",
        "seconds": 600, "checks": 5,
    },
    "C": {
        "samplesAndP95ms": {
            "coldCLI": [30, 6000], "handshake": [30, 15000], "firstResult": [30, 17000],
            "warm": [100, 600], "warmEdit": [100, 750], "parse": [100, 100],
            "compile": [100, 1000], "lookup": [100, 25], "semanticLookup": [100, 500],
            "forward": [100, 100], "reverse": [100, 1000], "project": [20, 180000],
            "leafEdit": [100, 2000], "dependencyEdit": [100, 45000],
        },
        "peakTreeGiB": {"single": 4, "project": 8}, "percentile": "nearestRank",
        "batchDeclarations": 100, "projectDeclarations": 1000, "modules": 50,
        "diamondPackages": 2, "invalidatedModules": 10,
    },
}
# These are commitments to private records, never filenames or URLs.
COMMITMENTS = """
generators seeds generatedInventory eligibleModules drawOrder scoringCode timeouts
independentFormalizations oracleReview publicSuites exposureReview priorRuns
modelRevision inferenceSettings prompts exampleOrder teachingMaterials toolAccess
feedback candidateOrder participantExperience recruitment counterbalancing adjudication
sampleWorkloads serialSchedule memoryAccounting
""".split()
PROFILE = "cpuModel cpuMode os image toolchains storage releaseFlags limits nativeReview".split()
COMMON = "id source statement family solution".split()
SEALED = COMMON + "domain pool environment proofOracle axiomOracle label review".split()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def fields(obj, keys):
    require(type(obj) is dict and obj.keys() == set(keys), "Missing or unknown fields")


def hashes(obj, keys):
    for name in keys:
        value = obj[name]
        require(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)
                and value not in ("0" * 64, digest(b"")), f"Invalid commitment: {name}")


def canonical(raw):
    value = json.loads(raw)
    require(encode(value) == raw, "Noncanonical or duplicate JSON field")
    return value


def check_signature(openssl, key, raw, signature):
    """Verify a raw Ed25519 signature with the fixed SubjectPublicKeyInfo prefix."""
    require(len(signature) == 64 and len(key) == 32, "Wrong signature or key length")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "key.der").write_bytes(bytes.fromhex("302a300506032b6570032100") + key)
        (root / "message").write_bytes(raw)
        (root / "signature").write_bytes(signature)
        result = subprocess.run(
            [openssl, "pkeyutl", "-verify", "-pubin", "-inkey", "key.der", "-keyform", "DER",
             "-rawin", "-in", "message", "-sigfile", "signature"],
            cwd=root, capture_output=True, timeout=15,
        )
        require(result.returncode == 0, "Invalid custodian signature")


def authenticate(pin, trust_bytes, raw, signature):
    require(pin == digest(trust_bytes), "Missing or mismatched external trust pin")
    trust = canonical(trust_bytes)
    fields(trust, ("custodianKey", "manifestSha256", "opensslSha256"))
    hashes(trust, trust)
    require(trust["manifestSha256"] == digest(raw), "Substituted manifest")
    executable = shutil.which("openssl")
    require(executable, "Missing OpenSSL signature verifier")
    openssl = Path(executable).resolve(strict=True)
    require(trust["opensslSha256"] == file_hash(openssl), "Substituted signature verifier")
    check_signature(openssl, bytes.fromhex(trust["custodianKey"]), raw, signature)
    return canonical(raw)


def verify_packet(pin, packet, inputs, validate):
    """Check committed bytes and recheck all inputs after validation."""
    paths = (*packet, *inputs)
    snapshot = qualify.source_snapshot(paths, executables=("openssl",))
    contents = []
    for path in packet:
        data = (ROOT / path).read_bytes()
        require(digest(data) == snapshot["inputs"][path], f"Changed packet file: {path}")
        contents.append(data)
    validate(authenticate(pin, *contents))
    require(snapshot == qualify.source_snapshot(paths, executables=("openssl",)),
            "Packet verification inputs changed")


def public_sources():
    """Map each required public occurrence ID to its source commitment."""
    from tests.search_cases import goals
    from tools.spec_catalog import METHODS, method_source

    def blob(path):
        return subprocess.check_output(["git", "cat-file", "blob", f"HEAD:{path}"], cwd=ROOT)

    sources = {}

    def add(locator, raw):
        key = digest(locator.encode())
        require(key not in sources, "Duplicate public locator")
        sources[key] = digest(raw)

    names = subprocess.check_output(
        ["git", "ls-tree", "-r", "--name-only", "-z", "HEAD", "--",
         "examples", "benchmarks", "tests/Counterexamples.lean"], cwd=ROOT,
    ).decode().split("\0")
    for name in names:
        if name.endswith((".lath", ".lean")):
            add(name, blob(name))
    pilot = json.loads(blob("benchmarks/pilot.json"))["answers"]
    for language, exercises in pilot.items():
        for name, attempts in exercises.items():
            for i, attempt in enumerate(attempts):
                add(f"pilot/{language}/{name}/{i}", attempt["source"].encode())
    grammar = tomllib.loads(blob("docs/specification/grammar.toml").decode())
    for name, pair in grammar["pairs"].items():
        for i, text in enumerate(pair):
            add(f"grammar/{name}/{i}", text.encode())
    for case in tomllib.loads(blob("docs/specification/judgments.toml").decode())["case"]:
        text = case["source"]
        require(text.count(case["original"]) == 1, "Invalid judgment mutation")
        add(f'judgment/{case["name"]}/0', text.encode())
        add(f'judgment/{case["name"]}/1', text.replace(case["original"], case["mutation"]).encode())
    require(len(METHODS) == 42, "Incomplete public method catalog")
    for phrase in METHODS:
        for i in (0, 1):
            add(f"method/{phrase}/{i}", method_source(phrase, reject=bool(i)).encode())
    queries = [case.source() for case in goals()]
    require(len(queries) == len(set(queries)) == 50, "Incomplete public search corpus")
    for i, source in enumerate(queries):
        add(f"search/{i}", source.encode())

    # A declaration used in multiple domains or catalogs has one library identity.
    sample = blob("docs/mathlib-sample.md").decode()
    declarations = re.findall(r"^\| [^|]+ \| `([^`]+)` \[", sample, re.MULTILINE)
    require(len(declarations) == len(set(declarations)) == 10, "Incomplete public Mathlib calibration set")
    index = json.loads(blob("docs/specification/theorem-index.json"))["theorems"]
    indexed = {row["name"] for row in index}
    require(len(index) == 46 and len(indexed) == 26, "Incomplete public theorem index")
    # Read the fixed catalog as data. Reject unexpected syntax without loading Lean.
    worker = blob("backends/lean/Search.lean").decode()
    catalogs = re.findall(r"private def catalog : Array Name := #\[([^\]]*)\]", worker)
    require(len(catalogs) == 1, "Missing or ambiguous public worker catalog")
    entries = [entry.strip() for entry in catalogs[0].split(",")]
    require(len(entries) == len(set(entries)) == 32
            and all(re.fullmatch(r"`[A-Za-z_][A-Za-z0-9_.]*", entry) for entry in entries),
            "Invalid public worker catalog")
    for name in sorted(set(declarations) | indexed | {entry[1:] for entry in entries}):
        add(f"mathlib/{name}", name.encode())
    return sources


def check_cases(public, cases, sources):
    require(type(public) is list and type(cases) is list, "Expected case arrays")
    known, inventory = set(), {}
    for row in public:
        fields(row, COMMON)
        hashes(row, COMMON)
        require(row["id"] not in inventory, "Duplicate public ID")
        inventory[row["id"]] = row["source"]
        known.update(row.values())
    require(sources.items() <= inventory.items(), "Missing or altered public source")
    counts, categories, index = Counter(), Counter(), {}
    invalid_bases = []
    originals, inputs = set(), set()
    for row in cases:
        require(type(row) is dict, "Invalid sealed commitment")
        pool = row.get("pool")
        extra = {
            "fresh": ["masks"], "invalid": ["category", "base"],
            "meaning": ["category"], "fault": ["category"],
            "mathlibSupported": ["declaration"], "mathlibBoundary": ["declaration"],
        }.get(pool, [])
        fields(row, SEALED + extra)
        hashes(row, row.keys() - {"domain", "pool", "category"})
        require(pool in (*PER_DOMAIN, "reading", "writing", "editing")
                and row["domain"] in DOMAINS, "Unknown stratum")
        require(known.isdisjoint(row.values()), "Public and sealed splits overlap")
        require(row["source"] not in inputs, "Duplicate sealed source")
        inputs.add(row["source"])
        require(row["id"] not in index, "Duplicate case ID")
        index[row["id"]] = row
        counts[pool, row["domain"]] += 1
        if pool in MUTATIONS:
            require(row["category"] in MUTATIONS[pool].split(), "Invalid variant class")
            categories[pool, row["category"]] += 1
        if pool == "invalid":
            invalid_bases.append(row["base"])
        # A faulty proof or correlated mutation can intentionally share its base statement.
        # Distinct original problems and library declarations cannot be counted twice.
        if pool not in MUTATIONS:
            keys = [row[k] for k in ("source", "statement", "family")]
            if "declaration" in row:
                keys.append(row["declaration"])
            require(originals.isdisjoint(keys), "Duplicate original or library declaration")
            originals.update(keys)
    for pool, n in PER_DOMAIN.items():
        require(all(counts[pool, d] == n for d in DOMAINS), f"Wrong stratum size: {pool}")
    for pool, labels in MUTATIONS.items():
        n = PER_DOMAIN[pool] * len(DOMAINS) // len(labels.split())
        require(all(categories[pool, label] == n for label in labels.split()),
                f"Unbalanced variants: {pool}")
    require(set(invalid_bases) == {k for k, row in index.items() if row["pool"] == "fresh"},
            "Expected one invalid proof per fresh manuscript")
    for row in cases:
        if row["pool"] == "invalid":
            base = index[row["base"]]
            require(all(row[k] == base[k] for k in ("domain", "statement", "family"))
                    and row["source"] != base["source"], "Invalid proof changed its task")
    return index


def check_schedule(schedule, index):
    """Anonymous primary slots only. A schedule contains no reader outcomes."""
    require(type(schedule) is list and len(schedule) == 12, "Missing primary cohort allocation")
    arms = ("Lath", "Lean")
    sizes = {"reading": 10, "writing": 2, "editing": 2}
    seen, counts, positions = set(), Counter(), Counter()
    for slot in schedule:
        fields(slot, sizes)
        assigned = set()
        for pool, n in sizes.items():
            trials = slot[pool]
            require(type(trials) is list and len(trials) == n, "Wrong activity length")
            domains, languages = Counter(), Counter()
            for i, trial in enumerate(trials):
                fields(trial, ("id", "arm"))
                key, arm = trial["id"], trial["arm"]
                require(arm in arms and key in index and index[key]["pool"] == pool,
                        "Unknown assignment")
                require(key not in assigned, "Repeated exercise for one reader")
                assigned.add(key)
                seen.add(key)
                domain = index[key]["domain"]
                domains[domain] += 1
                languages[arm] += 1
                counts[pool, arm, domain] += 1
                positions[pool, i, arm] += 1
            require(languages["Lath"] == n // 2, "Unbalanced languages")
            if pool == "reading":
                require(all(domains[d] == 2 for d in DOMAINS), "Unbalanced reading domains")
    require(seen == {k for k, row in index.items() if row["pool"] in sizes},
            "Unassigned cohort exercise")
    for pool, n in sizes.items():
        for arm in arms:
            totals = [counts[pool, arm, d] for d in DOMAINS]
            require(max(totals) - min(totals) <= 1, "Unbalanced activity domains")
            require(all(positions[pool, i, arm] == 6 for i in range(n)), "Unbalanced order")


def validate(doc):
    fields(doc, ("version", "fixedAt", "commissionedAt", "frozenAt", "policy", "requirements", "commitments", "platforms",
                 "public", "cases", "schedule"))
    require(type(doc["version"]) is int and doc["version"] == 1, "Unknown evaluation version")
    times = []
    for key in ("fixedAt", "commissionedAt", "frozenAt"):
        stamp = doc[key]
        require(isinstance(stamp, str) and stamp.endswith("+00:00"), "Expected UTC timestamp")
        value = datetime.fromisoformat(stamp)
        require(stamp == value.isoformat(), "Invalid timestamp")
        times.append(value)
    require(times[0] < times[1] < times[2] <= datetime.now(timezone.utc), "Invalid freeze order")
    require(doc["policy"] == {p: file_hash(ROOT / p) for p in POLICY}, "Stale policy or lock")
    require(encode(doc["requirements"]) == encode(REQUIREMENTS), "Changed budgets or cutoffs")
    fields(doc["commitments"], COMMITMENTS)
    hashes(doc["commitments"], COMMITMENTS)
    platforms = doc["platforms"]
    require(type(platforms) is dict and "linux-x86_64" in platforms, "Missing primary platform")
    for name, profile in platforms.items():
        require(name in ("linux-x86_64", "macos-arm64", "windows-x86_64"), "Unknown platform")
        fields(profile, PROFILE + ["cores", "memoryGiB", "localSSD", "fixedCpu", "dedicated"])
        hashes(profile, PROFILE)
        require(all(profile[k] is True for k in ("localSSD", "fixedCpu", "dedicated"))
                and type(profile["cores"]) is int and profile["cores"] == 4
                and type(profile["memoryGiB"]) is int and profile["memoryGiB"] == 32,
                "Incorrect runner profile")
    index = check_cases(doc["public"], doc["cases"], public_sources())
    check_schedule(doc["schedule"], index)


def verify(pin):
    require(pin, "Missing external LATH_E02_TRUST_SHA256")
    verify_packet(pin, PACKET, CHECK_INPUTS, validate)
