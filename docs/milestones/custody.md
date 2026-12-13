# Optional format for prospective evaluation commitments

This format lets an independent custodian share a signed study plan for
inspection. Development uses public inputs and requires no external packet.
Q04 checks the [evaluation protocol](../evaluation.md#freeze-before-testing)
before any scored trial. The [release criteria](../release/v1.0.0.md)
apply regardless of the format used. Running this helper gives no proof
or study credit.

## Custody and verification

The custodian retains the private inputs, answers, per-case Lean formalizations,
reviews, allocation records and signing key outside the development checkout.
An independent reviewer must examine each formalization, label and allowed
axiom set. Before freezing, the custodian also checks renamings, equivalent
variants, leaked solutions, prior exposures and pretraining uncertainty.
Only the following public artifacts belong in `docs/milestones/freeze/`.

| File | Contents |
| --- | --- |
| `manifest.json` | The prospective commitments described below |
| `manifest.sig` | Raw 64-byte Ed25519 signature by the independent custodian over all manifest bytes, including the final LF |
| `trust.json` | Exactly `custodianKey` (32 raw public key bytes in lowercase hex), `manifestSha256` and `opensslSha256` for the approved verification host |

Obtain the authorized signer's identity and the digest of the approved trust
record through a separately authenticated channel. The approving party checks
the signer, manifest identity, independence and chronology against its records.
Set `LATH_E02_TRUST_SHA256` from this external approval when checking a packet.
Computing that pin from the incoming files would let a sender replace the key
and message together. The suite locates OpenSSL 3 on the trusted host and
checks its binary digest before verification. Use a controlled local installation,
including the system libraries and cryptographic provider.

Use [E01 canonical JSON](qualification.md#closed-json-schema) for both JSON
files. All objects have closed field sets. Digests are lowercase SHA-256 over
exact bytes. The verifier rejects zero and empty-content commitments. Commit
the public artifacts before running the optional packet check.

```sh
python3 -m unittest -v tests.test_evaluation_manifest
python3 -m unittest -v tests.qualification_freeze
```

The first command checks structural controls and the published RFC 8032
section 7.1 test vector 2. It uses no human outcomes or study signatures.
The second explicitly checks a supplied packet. It requires the external
trust pin and checks the committed files, policies and verifier hashes
before and after validation. A missing artifact, invalid signature,
mismatch or detected split overlap fails this check. Q04 still requires
the independent review and complete exposure checks under the
[evaluation protocol](../evaluation.md). Keep private cases closed until C01. Only the custodian
may run C02–C04 against the sealed candidate and compare the actual inputs and
outputs with every commitment. Exposure requires disclosure, independent
review and a fresh preregistered split under the same thresholds.

## Manifest v1

The [validator](../../tools/evaluation_manifest.py) defines the field names
and exact counts. Every top-level field below is required.

| Field | Rule |
| --- | --- |
| `version` | Integer 1 |
| `fixedAt`, `commissionedAt`, `frozenAt` | UTC timestamps in Python ISO format ending in `+00:00`. Require `fixedAt < commissionedAt < frozenAt`. Fix model and teaching materials before commissioning private problems. Freeze after commissioning and before scoring. |
| `policy` | Exact path-to-digest map for every `POLICY` file, including the protocol, release vetoes, public fixtures and locks |
| `requirements` | Exact `REQUIREMENTS` object. Counts, budgets and numerical A/B/C cutoffs use integers. Time pairs give sample count and maximum nearest-rank P95 in milliseconds. Peak memory applies across all runs and descendants. |
| `commitments` | One digest per key in `COMMITMENTS`. These cover the generators, seeds and complete ordered generated inventory, sampling, scoring, model, teaching, independent oracle reviews, exposure history, cohort arrangements and performance procedure. Commit to the empty list if there were no prior runs. |
| `platforms` | Required `linux-x86_64` and each additional advertised native target. Include all `PROFILE` digests, `cores` 4, `memoryGiB` 32 and `localSSD`, `fixedCpu`, `dedicated` all true. Freeze the exact physical machine and any native equivalence review. |
| `public` | Array of public calibration commitments |
| `cases` | Ordered array of private case commitments |
| `schedule` | Twelve anonymous primary allocation slots |

Keep private answers and low-entropy labels confidential. A commitment to
a private record can include a private high-entropy nonce. For fields used
to compare splits, use the same deterministic encoding and comparison key
for equivalent values across both splits. A different salt per case would
defeat overlap checks. Preserve all encoding rules and keys with custody
records. Never include personal identifiers, raw labels or solution texts.

## Calibration and split checks

Each public entry has exactly five commitments. The `id` is unique per
occurrence. The `source` binds the exact input. The custodian assigns
`statement` to the canonical scoped mathematical task, `family` to its
equivalence class including renamings and close variants, and `solution` to
the normalized solution. For syntax-only examples use a normalized fragment
and expected interpretation. The custodian must assess the mathematical
content of these classifications independently. Hash equality checks can
only compare the classifications supplied.

`public_sources()` enumerates the required minimum from Git at the tested
revision. Hash UTF-8 locators for IDs and hash the listed source bytes.
Indexes start at zero. Use literal slashes in locators.

| Locator | Source |
| --- | --- |
| Repository-relative path | Every `.lath` and `.lean` file in `examples/` and `benchmarks/`, including `benchmarks/fixtures/explicit/`, and `tests/Counterexamples.lean`, as exact Git blobs |
| `pilot/{language}/{name}/{i}` | Each decoded submission source in `benchmarks/pilot.json` |
| `grammar/{production}/{i}` | Both decoded strings for every pair in `docs/specification/grammar.toml` |
| `judgment/{name}/{i}` | Each source in `docs/specification/judgments.toml` at index 0 and the exact single replacement at index 1 |
| `method/{phrase}/{i}` | Each [method example](../../tools/spec_catalog.py) at index 0 and its rejection control at index 1, as UTF-8 from `method_source` |
| `search/{i}` | The exact UTF-8 manuscript including its final LF from each of the 50 [public search cases](../../tests/search_cases.py) in generator order |
| `mathlib/{name}` | Each distinct fully qualified declaration name in the ten [public examples](../mathlib-sample.md), the [theorem index](../specification/theorem-index.json) and the [worker catalog](../../backends/lean/Search.lean), bound to the Lean and Mathlib pins |

Count a library name once even when both search catalogs expose it or
the index specializes it at two types. These locators exclude published
declarations from the scored library draw. They do not restrict which
lemmas may occur in a proof of a different task. The policy binds the
generators and both catalogs. Rebuild commitments after an input changes.

Add all other exposed material, including embedded tests and development
twins, with unique locator commitments. Recheck the inventory after changes.
Any matching public commitment in a sealed row blocks acceptance, including
a matching statement, family, solution or library declaration.

## Case inventory and allocation

Each case has the same five commitments plus `pool`, `domain` and digests
for `environment`, `proofOracle`, `axiomOracle`, `label` and `review`.
The last three bind the allowed axioms, expected outcome and independent
review record. The proof oracle includes the separately encoded Lean
original or the typed reference and expected response for a negative case.
Bind both language arms of a paired trial to one mathematical task.
Include fault or mutation details in the committed source when these form
part of the input. IDs and source digests must be unique.

Use the five `DOMAINS` and the exact `PER_DOMAIN` counts, totaling 660 cases
before reader and author exercises. Each `fresh` row adds a `masks` commitment
to two fixed choices. Use these same pairs for conversion and completion.
The two Mathlib pools add `declaration`, the digest of the fully qualified
name. Each `invalid`, `meaning` and `fault` row adds a `category` from
`MUTATIONS`. Balance each category globally within its pool. An `invalid`
row also cites its unique `base` fresh ID. Preserve that task's statement,
family and domain. A deliberate mutation may share a base statement within
the sealed split. Distinct original tasks cannot repeat a statement or family.

The remaining pools are `reading`, `writing` and `editing`. Each anonymous
slot contains these three arrays of 10, 2 and 2 trials respectively. A trial
has a case `id` and an `arm` of `Lath` or `Lean`. Split each slot equally
by arm, with two readings per domain, no repeated exercise and no unused
cohort case. Balance arm order at each position and distribute domains within
each activity and arm as evenly as the fixed denominators permit. Commit the
experience records and the full recruitment and adjudication plan privately.
The published allocation cannot establish actual recruitment, participation
or independent review.
