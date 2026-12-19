"""Recompute public A, B and C arithmetic after independent evidence intake.

These functions check consistency. They cannot verify a proof, authenticate an
outcome, establish participant independence or authorize a scored execution.
"""

from collections import Counter
from statistics import median, variance

from benchmarks import performance
from tools import evaluation_manifest as plan, fixture_intake
from tools.evaluation_manifest import fields, hashes, require


A, B, C = (plan.REQUIREMENTS[k] for k in "ABC")
ARMS = ("Lath", "Lean")
LIBRARY = ("mathlibSupported", "mathlibBoundary")
LEVELS = ("natural", "structured", "opaque", "unsupported")
METRICS = ("coldCLI", "handshake", "firstResult", "warm", "warmEdit", "parse", "compile",
           "lookup", "semanticLookup", "forward", "reverse", "project", "leafEdit", "dependencyEdit")


def count(value):
    require(type(value) is int and value >= 0, "Expected a nonnegative integer")
    return value


def bit(value):
    require(type(value) is bool, "Expected an explicit result")
    return int(value)


def select(index, pools):
    """Keep exactly the precommitted IDs, including failed attempts."""
    selected = {k: r for k, r in index.items() if r["pool"] in pools}
    counts = Counter((r["pool"], r["domain"]) for r in selected.values())
    expected = {(p, d): plan.PER_DOMAIN[p] for p in pools for d in plan.DOMAINS}
    require(counts == expected, "Changed domain or denominator")
    return selected


def correctness(index, outcomes, generated, judgments):
    """Check all A rows for one platform against the previously authenticated plan."""
    cases = select(index, ("fresh", *plan.MUTATIONS))
    fields(outcomes, cases)
    fields(generated, ("substitutions", "malformed", "edits", "documentedCoveragePercent", "errors"))
    for key in generated:
        require(count(generated[key]) == (A["allowedErrors"] if key == "errors" else A[key]),
                "Incomplete generated checks or unresolved discrepancy")
    fields(judgments, fixture_intake.required())
    for result in judgments.values():
        fields(result, ("directLean", "review", "pair", "mutation", "expected", "actual"))
        hashes(result, result)
        require(result["expected"] == result["actual"] and result["pair"] != result["mutation"],
                "Incorrect judgment mutation")
    totals = {domain: Counter() for domain in plan.DOMAINS}
    for key, case in cases.items():
        row = outcomes[key]
        pool = case["pool"]
        common = ("source", "proofOracle", "axiomOracle", "diagnostics", "dependencies", "evidence")
        extra = ("forward", "reverse") if pool == "fresh" else ("category", "reason")
        fields(row, (*common, *extra, "verified", "unauthorizedWrite"))
        hashes(row, common)
        require(all(row[k] == case[k] for k in common[:3]), "Changed case or oracle")
        require(row["unauthorizedWrite"] is False, "Unauthorized write")
        if pool == "fresh":
            require(all(row[k] is True for k in ("verified", "forward", "reverse")),
                    "Incomplete preservation or kernel result")
        else:
            require(row["verified"] is False and row["category"] == case["category"]
                    and row["reason"] == case["label"], "Wrong rejection or accepted mutation")
        totals[case["domain"]][pool] += 1
    return totals


def conversions(index, results):
    cases = select(index, ("fresh", *LIBRARY))
    fields(results, cases)
    # Keep zero categories in the published denominators, including after pooling.
    levels = {f"{group}.{level}": 0 for group in ("fresh", "mathlib") for level in LEVELS}
    totals = {domain: Counter(levels) for domain in plan.DOMAINS}
    for key, case in cases.items():
        row = results[key]
        fresh = case["pool"] == "fresh"
        extra = (("steps", "librarySteps", "localSteps", "masks", "firstHits",
                  "workUnits", "depth", "modelCalls") if fresh else ())
        fields(row, ("level", "checked", "recovered", "evidence", *extra))
        hashes(row, ("evidence",))
        level = row["level"]
        checked = level in ("natural", "structured")
        require(level in LEVELS and row["checked"] is checked, "Wrong conversion credit")
        require(bit(row["recovered"]) or checked, "Lost fallback source")
        require(checked or case["pool"] == "mathlibBoundary", "Unsupported required conversion")
        group = "fresh" if fresh else "mathlib"
        domain = totals[case["domain"]]
        domain[group + "." + level] += 1
        domain[group + ".checked"] += int(checked)
        if fresh:
            require(count(row["workUnits"]) == B["workUnits"] and count(row["depth"]) == B["depth"]
                    and count(row["modelCalls"]) == 0, "Changed completion protocol")
            steps = count(row["steps"])
            require(steps and count(row["librarySteps"]) <= steps
                    and count(row["localSteps"]) <= steps, "Invalid step denominator")
            for k in ("steps", "librarySteps", "localSteps"):
                domain[k] += row[k]
            require(row["masks"] == case["masks"] and type(row["firstHits"]) is list
                    and len(row["firstHits"]) == B["masksPerPair"], "Missing or substituted mask")
            domain["hits"] += sum(map(bit, row["firstHits"]))
    pooled = Counter()
    for domain in totals.values():
        pooled.update(domain)
        require(domain["mathlib.natural"] >= B["naturalMathlibPerDomain"]
                and domain["hits"] >= B["hitsPerDomain"], "Domain conversion or completion shortfall")
    for group in ("fresh", "mathlib"):
        for key in ("natural", "checked"):
            require(pooled[group + "." + key] >= B[key + group.capitalize()], "Conversion shortfall")
    require(pooled["hits"] >= B["firstHits"]
            and 100 * pooled["librarySteps"] <= B["maxLibraryPercent"] * pooled["steps"],
            "Completion or library dependence shortfall")
    return {"domains": totals, "pooled": pooled}


def writing(row, activity):
    require(activity in ("writing", "editing"), "Unknown activity")
    fields(row, ("elapsedMs", "verified", "tokens", "checks", "evidence"))
    hashes(row, ("evidence",))
    limit = B["writeMinutes" if activity == "writing" else "repairMinutes"] * 60000
    verified = bit(row["verified"])
    elapsed = count(row["elapsedMs"])
    tokens, checks = count(row["tokens"]), count(row["checks"])
    require(not verified or (0 < elapsed <= limit and tokens and checks), "Invalid author credit")
    return {"verified": verified, "elapsedMs": elapsed, "chargedMs": elapsed if verified else limit,
            "tokens": tokens, "checks": checks}


def by_domain(records, summarize):
    return {d: summarize([row for row in records if row["domain"] == d]) for d in plan.DOMAINS}


def reading_summary(records):
    return {"count": len(records), "rubric": [sum(v) for v in zip(
        *(r["items"] for r in records), strict=True)]}


def author_summary(records):
    summary = {k: sum(row[k] for row in records)
               for k in ("verified", "tokens", "checks", "elapsedMs", "chargedMs")}
    return dict(summary, count=len(records), medianMs=median(row["chargedMs"] for row in records))


def cohort(index, schedule, outcomes, papers):
    """Reduce anonymous slot records. Keep reader scoring separate from tool trials."""
    plan.check_schedule(schedule, index)
    fields(papers, select(index, ("paper",)))
    for row in papers.values():
        fields(row, ("comparison", "discrepancies"))
        hashes(row, ("comparison",))
        require(count(row["discrepancies"]) == B["paperDiscrepancies"], "Paper discrepancy")
    require(type(outcomes) is list and len(outcomes) == B["primaryReaders"], "Missing reader slot")
    ratings = {arm: [] for arm in ARMS}
    authors = {activity: {arm: [] for arm in ARMS} for activity in ("writing", "editing")}
    paired = []
    for slot, results in zip(schedule, outcomes, strict=True):
        fields(results, slot)
        points = Counter()
        for activity, assignments in slot.items():
            rows = results[activity]
            require(type(rows) is list and len(rows) == len(assignments), "Missing assignment")
            for assignment, row in zip(assignments, rows, strict=True):
                fields(row, ("id", "arm", "result"))
                key, arm = assignment["id"], assignment["arm"]
                require((row["id"], row["arm"]) == (key, arm), "Substituted assignment")
                result, domain = row["result"], index[key]["domain"]
                if activity == "reading":
                    fields(result, ("rubric", "adjudication"))
                    hashes(result, ("adjudication",))
                    rubric = result["rubric"]
                    require(type(rubric) is list and len(rubric) == 3, "Incomplete rubric")
                    score = list(map(bit, rubric))
                    ratings[arm].append({"domain": domain, "items": score})
                    points[arm] += sum(score)
                else:
                    authors[activity][arm].append(dict(writing(result, activity), domain=domain))
        paired.append(points["Lath"] - points["Lean"])
    report = {}
    for arm in ARMS:
        require(len(ratings[arm]) == B["readingsPerLanguage"], "Wrong reading denominator")
        report[arm] = dict(reading_summary(ratings[arm]), ratings=ratings[arm],
                           domains=by_domain(ratings[arm], reading_summary))
        items = report[arm]["rubric"]
        if arm == "Lath":
            require(sum(items) >= B["rubricPoints"] and items[2] >= B["decisive"],
                    "Reading threshold missed")
        for activity, metric in (("writing", "writeMedianMinutes"), ("editing", "repairMedianMinutes")):
            records = authors[activity][arm]
            summary = author_summary(records)
            report[arm][activity] = dict(summary, records=records,
                                         domains=by_domain(records, author_summary))
            if arm == "Lath":
                require(summary["verified"] >= B["verifiedPerActivity"]
                        and summary["medianMs"] <= 60000 * B[metric],
                        "Author threshold missed")
    report["pairedPointDifferences"] = paired
    report["pairedMeanStandardError"] = (variance(paired) / len(paired)) ** 0.5
    return report


def attempts(rows):
    """Accumulate all submissions. Exhaustion gives no success and costs the full allowance."""
    require(type(rows) is list and rows, "Missing agent attempt")
    tokens = checks = elapsed = 0
    solved = False
    for row in rows:
        fields(row, ("tokens", "checks", "elapsedMs", "verified", "unchanged", "evidence"))
        hashes(row, ("evidence",))
        require(not solved, "Extra submission after solution")
        require(tokens < B["tokens"] and checks < B["checks"] and elapsed < B["seconds"] * 1000,
                "Extra submission after budget exhaustion")
        tokens += count(row["tokens"])
        checks += count(row["checks"])
        elapsed += count(row["elapsedMs"])
        verified, unchanged = bit(row["verified"]), bit(row["unchanged"])
        if verified:
            require(unchanged and row["checks"] and row["tokens"] and elapsed,
                    "Unjustified or changed claim")
        solved = bool(verified and tokens <= B["tokens"] and checks <= B["checks"]
                      and elapsed <= B["seconds"] * 1000)
    return {"first": solved and len(rows) == 1, "solved": solved, "tokens": tokens,
            "checks": checks, "elapsedMs": elapsed, "charged": tokens if solved else B["tokens"]}


def agent_summary(records):
    first = sum(r["first"] for r in records)
    solved = sum(r["solved"] for r in records)
    failures = len(records) - first
    raw = {k: sum(row[k] for row in records) for k in ("tokens", "checks", "elapsedMs", "charged")}
    return dict(raw, count=len(records), first=first, solved=solved, initialFailures=failures,
                spontaneousRepairRate=(solved - first) / failures if failures else None,
                medianTokens=median(row["charged"] for row in records))


def agents(index, results):
    cases = select(index, ("generation", "repair"))
    fields(results, cases)
    report = {}
    for arm in ARMS:
        groups = {"generation": [], "repair": []}
        for key, case in cases.items():
            fields(results[key], ARMS)
            groups[case["pool"]].append(dict(attempts(results[key][arm]), domain=case["domain"], id=key))
        totals = {pool: agent_summary(rows) for pool, rows in groups.items()}
        domains = {pool: by_domain(rows, agent_summary) for pool, rows in groups.items()}
        generation = totals["generation"]
        report[arm] = dict(groups, totals=totals, domains=domains,
                           first=generation["first"], solved=generation["solved"],
                           repairs=totals["repair"]["solved"],
                           spontaneousRepairRate=generation["spontaneousRepairRate"],
                           medianTokens=generation["medianTokens"])
    result = report["Lath"]
    require(result["first"] >= B["agentFirst"] and result["solved"] >= B["agentGeneration"]
            and result["repairs"] >= B["agentRepair"], "Agent target missed")
    require(100 * result["medianTokens"] <= B["maxMedianTokenPercent"] * report["Lean"]["medianTokens"],
            "Agent token ratio exceeded")
    return report


def platforms(profiles, series):
    """Check each platform separately with the public reducer. Never merge sample pools."""
    fields(series, profiles)
    require("linux-x86_64" in profiles, "Missing primary target")
    limits = [[job.samples, ms] for job in performance.PLAN for _, ms in job.limits_ms]
    require(dict(zip(METRICS, limits, strict=True)) == C["samplesAndP95ms"], "Changed C limits")
    for job in performance.PLAN:
        group = "project" if job.name in ("project", "leaf", "dependency") else "single"
        require(job.peak_gib == C["peakTreeGiB"][group], "Changed C memory budget")
    result = {}
    for name in profiles:
        metrics, breaches = performance.summarize(series[name])
        require(not breaches, f"Budget breach on {name}: {breaches}")
        result[name] = metrics
    return result
