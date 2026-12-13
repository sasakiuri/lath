# Optional packet for independent Lean fixtures

Development and K02 use public examples and mutations without requiring a
signed packet. C02 requires [independent Lean targets and review](../evaluation.md#a-mathematical-correctness)
for every judgment. The packet format below is optional.

A reviewer separate from the people and agents implementing the compiler
must write public Lean targets directly from the [manuscript rules](../specification/language.md).
Start from the original mathematical task. Do not read a generated
translation into the expected side. Use no sealed evaluation material.
For each judgment provide a valid pair, a grammatical mutation and the
specific difference it should expose. Require independent review of the
actual formulas, scope, structure choices and dependency inventory. Include
definition bodies, ordered hypotheses and casts. Check the authored Lean
in the approved environment. An open claim needs a typed proposition,
never an axiom inserted to complete a proof.

## Public packet

Use the [canonical encoding](qualification.md#closed-json-schema). Store
three public files under `docs/milestones/independent/`. Follow the
[signature procedure](custody.md#custody-and-verification) with the
reviewer's own key. Here the signed bytes are `fixtures.json`, the detached
signature is `fixtures.sig` and `trust.json` pins the public key in
`custodianKey`, the SHA-256 of `fixtures.json` in `manifestSha256` and the
approved verifier digest in `opensslSha256`. A separate approving party
must check independence, direct authorship, correctness, actual coverage and
the review record before supplying the trust digest through an authenticated
channel. Use `LATH_S04_TRUST_SHA256` for this digest. Never derive it from an
incoming packet or reuse an evaluation study approval.

The signed document contains the following fields.

| Field | Required contents |
| --- | --- |
| `version` | Integer 1 |
| `inputs` | Repository path to exact SHA-256 for every `INPUTS` entry in [the validator](../../tools/fixture_intake.py) |
| `authorship` | The explicit declaration `independent-direct-lean` |
| `review` | Immutable reference to the reviewed provenance, conflicts assessment, Lean checks and findings |
| `pairs` | Nonempty ordered array of public cases |

Each case has a unique string `id`, a nonempty array `covers` of judgment
IDs, original Lath `source`, changed Lath `mutation`, expected `difference`,
the independently written `lean` source and ordered `targets`. Each target
records `name`, `kind` (`definition` or `proposition`), exact Lean `signature`
and `body` text (null for a proposition), and explicit arrays of selected
`structures` and allowed `dependencies`. Both manuscripts must parse. The
intake rejects identical syntax after ignoring byte ranges, horizontal
spacing, comments, blank lines and the spelling of line endings. A token
change alone cannot establish a mathematical difference. The independent
reviewer checks that each mutation exercises every claimed rule and that
the stated difference is correct. List the required judgment,
method and signature identifiers with the following command.

```sh
python3 -c 'from tools.fixture_intake import required; print(*sorted(required()), sep="\n")'
```

Run the public controls with `python3 -m unittest -v tests.test_fixture_intake`.
To inspect a supplied packet, commit the approved public files and run
`python3 -m unittest -v tests.qualification_fixtures`. The helper checks
the committed inputs, policies and verifier hashes before and after
validation. It requires the external trust pin and checks the signature,
inventory and syntactic preconditions. It never executes submitted Lean
or certifies the accuracy of the review. C02 must check the originals,
compare the candidate against each independent target and detect every
specified semantic difference.
