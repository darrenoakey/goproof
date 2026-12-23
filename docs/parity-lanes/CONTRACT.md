# Parity lanes: ownership and shared rules

Goal: every active file under `src/test/resources/regressions` of Gobra v26.09
(commit `d2c5af5450540c502855e53f4a5af1ba7630c41f`, 1182 files) gets the
verdict upstream annotates, from Go code only. Last measured, at `3be3e69` with
`goproof-native package`: 34 agree, 2 disagree, 1146 undecided, but with an
include directory that upstream does not set, so to be measured again by the
rules of `review/COMPARISON.md`. One of the 34 was not earned: a file with
refused functions was called proved. Undecided is
never a pass, and nobody claims parity from source reading.

Paths below are relative to `/Volumes/Gumby/worktrees/goproof-public/native`.

- Upstream, read-only, shared by all: `upstream/gobra-d2c5af5` (the regressions
  corpus and `src/main`). Do not fetch another copy.
- Silver at the commit Gobra pins, read-only: `upstream/silver-f02e701`
  (`src/main/scala`, `src/test/scala`). It holds Viper's own language rules and
  the test library that reads upstream's annotations.
- Last survey: `evidence/packages/3be3e69/all-upstream.json`.
- Each lane works only in its own worktree `lane-NAME`, on branch `lane/NAME`.
  `phase2` is the integrator's. Other worktrees are finished work: read them,
  reuse their commits, do not edit them.

## Lanes and the files each may change

`F` is `internal/nativegobra/front`, `V` is `internal/nativegobra`. New files
use the lane's prefix, tests included. A lane also owns
`docs/parity-lanes/NAME/`.

| Lane | Subject | May change |
|---|---|---|
| inventory | blockers of all 1182 files, coverage attribution | its docs directory only |
| frontend | parsing, typing, spec lowering, diagnostics: pure functions, constants, strings, structs, ADTs, domains, closures, generics of the spec language, termination clauses | `F/raw.go`, `F/raw_const.go`, `F/raw_pure.go`, `F/raw_opaque.go`, `F/raw_ghost.go`, `F/expr.go`, `F/contract.go`, new `F/raw_fe_*.go`, `V/raw_fe_*` |
| types | typing of Go's own types, exact diagnostics: arrays, slices, maps, pointers, structs, sized integers, strings, functions, conversions, composite literals, `len cap new make`, comparison, `:\|` | new `F/raw_ty_*.go`, `V/raw_ty_*` |
| flow | early return, several assignments and results, `range`, `switch`, other assignment operators, `defer`, recursion, packages without functions, import forms | new `F/raw_flow_*.go`, `V/raw_flow_*`, `F/raw_package*.go` |
| heap | pointers, aliasing, fractional permissions, arrays, slices, records, ghost pointers | `F/raw_perm.go`, `F/raw_fieldperm.go`, `F/raw_array*.go`, `F/raw_slice*.go`, `F/raw_record*.go`, `V/slices.go`, new `F/raw_heap_*.go`, `V/raw_heap_*` |
| abstraction | predicates, fold and unfold, interfaces, implementation proofs, channels, mutexes, goroutines, atomics and invariants | new `F/raw_abs_*.go`, `V/raw_abs_*` |
| collections | sequences, sets, multisets, dictionaries, options, their comprehensions and conversions | new `F/raw_coll_*.go`, `V/raw_coll_*` |
| solver | theories: integers, arrays and maps, collections, quantifiers, rational permission amounts | `solver/**`, `V/linear.go`, `V/affine.go`, `V/replay.go` |
| review | independent verdict comparison, receipts, negative controls | `cmd/goproof-parity/**`, new `V/raw_review_*_test.go` |
| review-2 | independent reading of the proof side, second reader: the heap store, cells and lowering, solver theories and `F/raw_th_*`, `F/raw_flow_range.go`, `F/raw_flow_outline.go`, `F/raw_flow_defer.go`, packages on the shared path | `docs/parity-lanes/review/PROOFS2.md`, new `V/raw_review2_*_test.go` |
| review-typing | independent reading of parsing and typing rules against upstream: `F/raw_fe_*` except lowering, `F/raw_ty_*`, `F/raw_coll_typ*`, `F/raw_abs_typing.go`, `F/raw_abs_channel.go`, `F/raw_th_*` typing | `docs/parity-lanes/review/TYPING.md`, new `V/raw_review_typing_*_test.go` |
| integrator | control flow, scoping, packages, prover interface, decision receipts | everything else, including `F/raw_jump*.go`, `V/prove.go`, `go.mod`, `docs/parity-packages/**` |

`review` reads whatever can lead to a proof: lowering, stores, the executor, the prover,
the solver and the package loader. `review-typing` reads whatever can lead to a type error or let
one pass. Neither reads its own code.

`frontend` keeps the parser, the checker's core (names, scopes, declarations,
ghost code, specifications, literals, arithmetic, logic, assignment), and calls,
functions without a body, pure functions and methods with their lowering. Two parts
moved, typing and lowering together: quantifiers, ADTs, `match` and domains to
`solver` (new files `F/raw_th_*.go`, `V/raw_th_*`); closures, closure
specifications, `assume`, `inhale`, `exhale`, `refute`, labelled `old`, `asserting`
and `assert by` to `abstraction` (`F/raw_abs_*.go`). A core key that moves is removed
by `frontend` when the new owner registers it. Typing of a Go type is `types`', its
lowering `heap`'s where memory is involved. `types` also has the typing of `acc(e)` for
memory (`form:acc:KIND`), and the lowering of structs and arrays that are values and
not in memory (new files `F/raw_ty_lower_*.go`): literals, fields, elements, equality,
zero and arbitrary values, assignment to a part. `inventory` also checks which registered keys are missing or taken twice (`keys.py`).

A change needed in someone else's file is a request: write the exact hunk and
the reason to `docs/parity-lanes/NAME/REQUESTS.md` and say so in the report.

## Boundaries

- **Lowering to prover.** Front-end lanes lower to the existing `Function`,
  `Expr` and `Query` types. A new form goes through REQUESTS.md first.
- **Prover to solver.** The solver lane owns `docs/parity-lanes/solver/API.md`:
  exported Go signatures and exact meaning, with three answers: holds, a
  counterexample, unknown. Consumers code against that file. The solver module
  imports nothing from GoProof and stays usable on its own.
- **Predicates to permissions.** `abstraction` treats a predicate instance as an
  opaque resource with a fractional amount; `heap` owns the amounts and what
  access to a location means. Their interface is
  `docs/parity-lanes/heap/RESOURCES.md`, written by `heap`.
- **Blockers.** `inventory` owns `docs/parity-lanes/inventory/blockers.json`:
  per file, its sha256, expected verdict and annotated sites, every construct
  outside the fragment, and one lane as first owner. Until it exists, lanes
  choose files from the corpus directories themselves.
- **Verdicts.** `review` compares only with upstream `ExpectedOutput`
  annotations and never takes an expectation from native output.
  `docs/parity-packages/control/RECEIPTS.md` governs stored decisions.

## Soundness

Anything not fully modelled is refused with a reason and stays undecided. A
timeout, an unsupported construct, an inconsistent precondition or an unproved
callee is never a proof. No type error may be reported for legal Go or Gobra.
Upstream fixtures are pinned byte for byte with their sha256, and every slice
needs positive and negative fixtures, frozen before the code.

## Hold, in force until the integrator lifts it

No `go build`, `go test`, `go vet`, `go run`, `gopls`, oracle runs or survey
runs. Allowed: reading, writing source, `gofmt -l`, `python3 -I` scripts of a
few seconds that only read or count, `git` in your own worktree. Main also runs
releases and renders: no background jobs, no polling loops, nothing over a
minute. Temporary files go under `tmp/lane-NAME`, not on the system disk.

Commit to your own branch. During the hold every commit message says "not
compiled". Say "written", not "works", for anything that has not run.

Never: push, release, CI or production changes, metered services, sending
private code anywhere, JVM, cgo or an external solver, cryptanalysis, exploit
work, subagents of your own.
