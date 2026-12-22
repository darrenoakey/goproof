# Exact-source proof: the verdict guard in the goal loop

Second production-source slice, continuing `PRODUCTION-GUARD.md`. The proved
function is **the production predicate the verifier's goal loop actually
calls** before it will report "proved".

## The integration — real caller, real code

`internal/nativegobra/prove.go` runs the per-goal loop. It now decides each
goal through the guard:

```go
if guard.GoalDecision(solverOutcome(r.Status)) {
    // discharged; continue to the next goal
} else {
    switch r.Status { case solver.SAT: /* counterexample */ ... default: /* unknown */ }
}
```

`guard.GoalDecision` (`internal/guard/verdict.go`) is annotated with the
contract `GUARD-VERDICT-DISCHARGED` and is the function the verifier proves.
It is the gate that keeps unknown/unsupported from passing: a goal is
discharged only on UNSAT, so the "proved" return is reached only when every
goal is discharged.

## Why the predicate is over a plain three-value domain

The native frontend's verified subset admits only the `time` import
(`front.go:376`) and only scalar int/bool parameters. Two earlier attempts
to put the mapping inside the guard package were **correctly refused** by the
verifier ("unsupported import", "unsupported parameter of type string"). The
sound design keeps the guard package import-free and provable, and moves the
one-line mapping to the real call site, where the real `solver.Status` lives.

**The mapping is the trust boundary, stated exactly:** `solverOutcome`
(`prove.go`) maps `solver.UNSAT→Discharged`, `solver.SAT→Refuted`, and
anything else→`Undecided`. An unrecognised status can never pass. This
mapping is reviewable at the call site but is **not machine-checked**; it is
outside the verified subset. It is the one unproved link between the proved
predicate and the real solver.

## Three proofs under ONE frozen contract

Contract text and `contract_sha256` are byte-identical across all three.
Only the body differs.

| Variant | Body | Verdict | Counterexample |
|---|---|---|---|
| **Real fixed source** | `discharged = outcome == Discharged` | **proved** (exit 0, 4 VCs) | — |
| **Original unsafe arm** | `outcome == Discharged \|\| outcome == Refuted` | **refuted** (exit 1) | `outcome = 2` |
| **Guard removed** | `discharged = true` | **refuted** (exit 1) | `outcome = 2` |

`outcome = 2` is a **refutation** (SAT) wrongly counted as a proof — the exact
failure mode that would let a counterexample pass as verified. The unsafe arm
is the realistic bug: "any decided answer counts." The result-arity guard
stays `proved` in all three runs, confirming the contract was frozen.

## Regression — and the bug the regression caught

Editing `prove.go` touches the core proof path, so the three pinned corpora
were replayed. They caught a **real, pre-existing regression**: expanded had
silently dropped from 6/6 to 5/6. Direct probing (not reasoning) showed
`fail7` — a symbolic array read carrying a `requires` — was being claimed by
the array-**local** lane because the `requires` keyword alone selected it,
routing it away from the mathematical lane that proves it. The dispatch now
distinguishes by operator: `=` store or whole-array `:=` → local; cell-read
`:=` or a contract clause alone → math; initializer shape → initializer. All
four probe cases resolve correctly, and the regression is gone.

This regression predates the verdict edit; the verdict edit merely surfaced it
by running the first full replay since. Final: **frozen 25/25, expanded 6/6,
arrays 1/6** — all unchanged from their prior verified values.

## What this does and does not establish

**Established:** the production verdict guard satisfies its contract; the two
ways of getting it wrong are each refuted with the precise counterexample; the
guard is genuinely wired into the goal loop; and the core-path edit changed
no verdict on any pinned corpus.

**Not established:** the guard is proved, but **the goal loop that calls it
is not.** The contract covers `GoalDecision`, not `prove.go`. The
`solverOutcome` mapping is the named unproved link. The SAT backend, encoders,
extractor, contract semantics and verdict plumbing remain trusted (see
`AUDIT-MATRIX.md`). No independent checker was used.

## Reproduce

```sh
go build -o /tmp/goproof-native ./cmd/goproof-native
/tmp/goproof-native check -dir internal/guard                  # proved, exit 0
/tmp/goproof-native check -dir selfverify/verdict-unsafe       # refuted, exit 1
/tmp/goproof-native check -dir selfverify/verdict-removed      # refuted, exit 1
```
