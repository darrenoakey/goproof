# Pinned native acceptance matrix

This is a deliberately incomplete differential gate, **not** a Gobra compatibility claim. It runs the native frontend and solver directly, not the locked `goproof-native` wrapper. It does not execute Gobra, Viper, a JVM, any external solver, or a fallback; it does not run fixture programs either.

From the repository root (Go 1.23 or newer):

```sh
CGO_ENABLED=0 GOWORK=off GOMAXPROCS=1 go build -p=1 -o /tmp/goproof-parity ./cmd/goproof-parity
/tmp/goproof-parity -fixtures docs/parity-fixtures
/tmp/goproof-parity -fixtures docs/parity-fixtures -json
CGO_ENABLED=0 GOWORK=off GOMAXPROCS=1 go test -p=1 ./cmd/goproof-parity
```

The binary's exit codes are `0` only if every pinned case matched, `1` for a complete **report** with one or more non-matches, and `2` for an invalid pin, usage, or reporting error. The current 25-row corpus exits `0`; the Go tests require every row and independent mismatch controls to agree. Passing this inventory is not full upstream conformance. Don't coerce the executable into returning green in an acceptance gate. There is no case filtering or allowlist. JSON includes all rows, categories, reference evidence or adaptation expectations, actual native outcomes, status counts, and a `complete` flag. `-timeout` bounds each case independently (default 5s). The frontend is synchronous: if it returns after the deadline, the case is not accepted; the solver receives the deadline context.

## What the rows mean

| Result | Meaning |
| --- | --- |
| `matched` | An adaptation matched its expected function verdicts and locations, or an unchanged `.gobra` file matched its mapped proof or type-rejection verdict and diagnostics. |
| `mismatch` | A decisive native result disagreed, or the checked function inventory differed. |
| `unsupported` | The native frontend refused a form it does not model; the reason is reported. This is neither a mapped type rejection nor a failing proof obligation. |
| `unknown` | A native attempt did not yield a decision (including inconsistent preconditions or a model boundary), or the replay was canceled. |
| `timeout` | The native deadline elapsed. |
| `unported` | Even if the native frontend and solver return a verdict for raw source, there is no equivalent reference replay or diagnostic mapping for it in this pin. |

[`manifest.json`](manifest.json) fixes the denominator at 15 raw reference cases and ten native adaptations. It covers assertion/backend fixtures, constant and dynamic bitwise operators, shift preconditions, type rejection, compound assignments, 32- and 64-bit and intermediate overflow, heap/fractional permissions, loop invariants, quantifiers, modular call preconditions, and entry-state/defer. The raw rows retain the upstream feature categories even when the native tool cannot parse their syntax. Native subcases exercise scalar assertion and entry-state behavior and explicit widths; these are not coverage of backend selection, heap snapshots, or Gobra’s configurable integer model. In particular, the adaptation for constant `&` does not replace it with a folded literal to obtain a match.

The current gate reports **25/25 matched** and `complete=true` for this inventory only. Matches include ten adapted Go controls and the unchanged
`silicon.gobra` and `carbon.gobra` Boolean assertions and `overflow_int64.gobra`
with `--overflow`. The numeric original matches all three pinned source
diagnostics. The two constant-bitwise originals add seven proved functions
(52 assertions, including values larger than 64 bits), and ten exact
source-line type rejections. The unchanged `integer_bitwise_rejected.gobra`
matches all seven ghost `integer` bitwise and shift rejections; see
[raw ghost integer typing](raw-ghost-integer.md). The positive constant fixture has historical
smoke evidence; the negative fixture uses pinned `ExpectedOutput` metadata
and was not rerun with a JVM. A type rejection match is separate from proof:
all expected sites must have actual mapped type errors, with no omissions,
extras, placeholders, or unsupported syntax standing in for one. The native solver
independently replays both assertion failures at line 12, column 5; the
pinned Silicon run records that column and the Carbon annotation gives the
line only. Those are language-diagnostic matches, **not** proof that either
upstream backend option is implemented. The [original record heap fixture](raw-field-permissions.md) now checks both
bodies; the two extra rows check a related half-permission Boolean
read and an independent negative write mutation. The [original ghost-local loop](raw-ghost-loop.md) now verifies its
invariant with establishment and preservation obligations; mutation and
role-separation controls remain independently checked. Selected same-package modular scalar calls and
concrete call-site `precondition_error` diagnostics have separate [native
controls](modular-calls.md). The unchanged pure-function discarded-result fixture matches both
annotated call-site failures; its infeasible callee is still not a proof.

The unchecked dynamic-bitwise slice adds the unchanged `bitwise-or-assign`
and `bitwise-operators-fail1` originals. The first checks the complete scalar
assignment sequence and consistency of its symbolic post-state; it has no
user assertions. The second matches one abstract equality refutation and two
negative shift-count checks. An abstract refutation is an interpretation of
Gobra’s uninterpreted operators, **not** a counterexample to concrete Go
bitwise arithmetic. Negative shift counts are checked independently before
reasoning about results. Arbitrary shift counts, arithmetic or ordering on
uninterpreted results, contracts, checked-mode dynamic bitwise operations,
and ghost `integer` remain outside this slice.

The scalar [defer controls](defer.md) are checked separately. They do not
clear the pinned heap/defer row or change the strict denominator. See also
the [integer heap and permission-transfer controls](integer-heap.md) and
[conditional heap controls](conditional-heap.md), plus the
[raw conditional heap adapter](raw-conditional-heap.md) and
[raw lexical scope evidence](raw-heap-scope.md), and
[raw mathematical heap semantics](raw-heap-math.md). The unchanged raw
[defer fixture now matches](raw-defer-return.md), with proof of all eight bodies.

The [checked heap and array increment](checked-storage.md) matches all four
source diagnostics in `subexpression_overflow.gobra` and proves both safe
original bodies.

The [quantified record controls](raw-record-quantifiers.md) prove the
original interval assertion and verify the impossible-entry method only
conditionally, retaining both refutations.

The [checked record replay](record-replay.md) reproduces all ten pinned
`--int32` diagnostics and retains the modular caller and abstract loop
evidence separately from ordinary proof and execution counterexamples.

The raw entry reads the already pinned `.gobra` bytes directly. It supports
selected scalar functions and direct local calls, single-line contracts and
assertions, and input-only `old(x)` in postconditions. Dynamic integer code
requires explicit checked mode; unchecked raw package constants and their
compile-time assertions use the shared Go constant rules in a separate
restricted path. Ghost pure `integer` functions are type-checked only for
the bitwise and shift rejection rule; they are never lowered to a proof.
Other ghost code, loops, heap, permissions, quantifiers, and unimplemented
options are refused. A raw constant-only file with mapped
type errors can be replayed as a rejection; an accepted declaration-only file
cannot count as a proof.

Go adaptation rows use fixed 64-bit Go `int` sizing and `.go.txt` prevents accidental inclusion as a Go package. The raw entry keeps the original `.gobra` filename, byte offset, line and column; adaptation outcomes translate their virtual filename back to the manifest path. Positive controls report the function's declaration site; negative ones report the obligation site. A fixture gets no match for parse success or unsupported syntax. All recorded diagnostics must match; a run returning only the first failure in a function cannot match a reference that expects multiple failures in that function.

## Reference provenance

The originals are unchanged Gobra [`v26.09` regression resources](https://github.com/viperproject/gobra/tree/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/test/resources/regressions/features), commit `d2c5af5450540c502855e53f4a5af1ba7630c41f`. Each upstream path and local content hash is recorded in the manifest. The copied files retain their [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) notices; the upstream [license](https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/LICENSE) explicitly excludes `src/test/resources` from MPL-2.0. The separately stored adaptations are also dedicated to CC0 and describe every relevant departure from their source. No Gobra implementation code or binaries are distributed here.

* `historical-smoke`: [saved prior observations](historical-smoke.txt) for five originals. The Gobra jar checksum and Z3 4.16.0 version are retained; only the local jar path was replaced by its basename. The prior smoke used `--packageTimeout 25s --disablePureFunctsTerminationRequirement`, selected the manifest's extra flags per fixture, and staged the original under `test.gobra`. The log order of diagnostics is not significant. This runner never refreshes the log.
* `upstream-annotations`: the checked-in `ExpectedOutput` annotations are the expectation, not evidence of execution. Positions here name the nominated following source line; there is no observed column.
* `upstream-regression-convention`: the source has no expected-error annotation. A reference success is expected from the upstream suite convention, not observed in the local historical smoke.

The executable pins the manifest bytes, and the manifest pins the originals, adaptations, and historical log. A missing row, missing file, changed source, or unlisted fixture fails before native replay. To update this gate, review the provenance and expectations, update the manifest and its digest in `cmd/goproof-parity/corpus.go`, and update the corpus tests. Never remove an unsupported case just to turn the aggregate green.
