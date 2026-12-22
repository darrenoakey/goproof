# Remaining record replay boundaries

Replay the frozen inventory from the native development worktree:

```sh
CGO_ENABLED=0 GOWORK=off GOMAXPROCS=1 ./scripts/check-native-development.sh --strict
```

The script checks both Go modules and runs the strict native verifier with an
empty `PATH`. Exit 1 remains correct for a matrix with any non-match. Neither
fixture bytes, recorded flags, expected sites, nor match policy change here.
The pinned comparison uses upstream expected outcomes and the historical
pinned overflow transcript, not a newly run JVM.

## Checked record overflow: encoding versus solver

Gobra v26.09 [`OverflowChecksTransform`](https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/ast/internal/transform/OverflowChecksTransform.scala#L85-L176)
applies `genOverflowChecksExprs` to the receiver and arguments of a method
statement. The emitted assertion is anchored at the argument's `expr.info`
and checks its integer subexpressions. The [literal desugaring](https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala#L3235-L3247)
attaches the literal-value metadata to `StructLit`. Native checked aggregate
arguments now use that source anchor: `103:20` is the opening brace, not the
type name at `103:16` or the multiplication at `103:29`. The witness remains a failing multiplication.
Local literals and non-overflow checks are not relocated. Nine of ten
pinned overflow diagnostics now match.

- **`rect.smallerArea`**: native checked inlining reaches a replayed overflow
  in `rect.area` and labels the caller blocked. Under an independent method
  body/contract translation, the call can be checked modularly without
  importing a global proof of the callee's body into that caller. This is an
  encoding/verification-composition difference, not a failed bit-vector
  calculation. Native cannot count the blocked function as a proof.
- **`whileCheck`**: the upstream transform checks the condition before the
  generated `While`, and generates checks for assignments in the body.
  Native's generic loop cut checks the condition of an arbitrary head as
  well, so it stops at an abstract `87:6`, before the pinned body diagnostic
  `89:3`. A head admitted by a weak cut is not a replayable execution.
  Moreover, when `x` reaches `MaxInt32`, actual Go wraps the expression
  `x+1` in the guard; the native verifier cannot present the upstream
  mathematical-body diagnostic as a concrete Go trace. Reproducing that
  specific oracle needs distinct raw checked-loop obligation placement and
  provenance, not a relaxed column or a dropped invariant check.

## Quantified records: expected upstream success is not feasibility

`forall-simple2.gobra` has an annotation-free upstream success expectation.
The [pinned Gobra desugaring](https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala#L4937-L4942)
uses a pure universal for pure assertions. Its [Silicon model](https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/supporters/MethodSupporter.scala#L94-L112)
produces the preconditions into the state used to verify the body. This
establishes conditional verification, not that any call satisfies the
preconditions. Both clauses at lines 11–12 assert that **every** point
satisfies `p.x < p.y`; the explicit trigger does not restrict the domain.
The valid point `(0,0)` refutes each clause independently. Native replay now
retains both falsifying instances, and `test1` correctly remains a non-proof
under the non-vacuity policy. `test2` separately proves its universal interval
implication. This is an explicit acceptance distinction, not missing solver
theory for these linear formulas.

The 25 fixtures remain a pinned, narrow compatibility gate, not full upstream
conformance. The immediate remaining gaps are raw checked loop/method
obligation semantics and the explicit feasibility distinction, ahead of
broader language, Viper permissions, solver and wrapper conformance.
