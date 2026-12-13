# Deferred premise regression

At `cca66c89d32ff88dc7ff909a86a906f578011b9d` the initial public
index controls passed. A further check exposed a pending statement used
as a fact in the next step. The original N01 evidence at `802833c`
cannot establish acceptance. Reproduce the failure with the development
release build on that checkout.

```sh
target/release/lath-preview search-batch <<'JSON'
[{"unit":"Probe","source":"lemma wrong\nlet x : ℕ\nshow x < x\nproof\nhave falsehood : x < x by automatic reasoning\nby ?goal\nend\n","budget":512}]
JSON
```

The first step had `search.no_match`. The second returned the unsupported
`falsehood` as a local candidate and used it twice in `lt_trans`. Both
candidates had empty missing-premise lists. No proof was verified, but
the suggestions incorrectly implied that the support was available.
Keep the prior claim visible as a deferred premise. It cannot support
a candidate, a substitution, a case split or a witness property in search.
Keep actual local assumptions available.
