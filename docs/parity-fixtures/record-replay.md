# Pinned record replay and broader acceptance

Replay the frozen inventory from the native development worktree:

```sh
CGO_ENABLED=0 GOWORK=off GOMAXPROCS=1 ./scripts/check-native-development.sh --strict
```

The script checks both Go modules and runs the strict native verifier with an
empty `PATH`. Exit 0 now covers this 25-row inventory; a non-match still makes the runner
exit 1. Frozen fixture bytes, flags, and expected sites remain identical.
The raw oracle comparison distinguishes conditional and abstract judgments.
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
Local literals and non-overflow checks are not relocated. All ten pinned overflow diagnostics now match.

- **`rect.smallerArea`**: the checked raw caller is verified under the declared
  (here empty) contracts of its calls. It does not substitute unchecked
  `area` arithmetic into the comparison. `rect.area` retains its separate
  counterexample; hence this is not an unconditional caller proof. Strict
  raw replay requires real caller obligations and the exact independently
  matched callee failure, not a generic blocked status.
- **`whileCheck`**: the upstream transform checks the condition before the
  generated `While` and checks assignments in the body. At the raw checked
  loop cut, the guard is read mathematically rather than as wrapped Go
  arithmetic. An admitted head at `MaxInt32` refutes the body overflow
  obligation at `89:3`; the result is labeled a replayed abstract loop-head
  witness, not a Go trace. Go wraps `x+1` at that head, so the concrete Go
  loop exits rather than taking the body. The native Go mode is unchanged.

## Quantified records: expected upstream success is not feasibility

`forall-simple2.gobra` has an annotation-free upstream success expectation.
The [pinned Gobra desugaring](https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala#L4937-L4942)
uses a pure universal for pure assertions. Its [Silicon model](https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/supporters/MethodSupporter.scala#L94-L112)
produces the preconditions into the state used to verify the body. This
establishes conditional verification, not that any call satisfies the
preconditions. Both clauses at lines 11–12 assert that **every** point
satisfies `p.x < p.y`; the explicit trigger does not restrict the domain.
The valid point `(0,0)` refutes each clause independently. Native replay now
retains both falsifying instances, and `test1` is verified only under the
declared inconsistent assumptions; it is not an executable or unconditional
proof. `test2` separately proves its universal interval
implication. This is an explicit acceptance distinction, not missing solver
theory for these linear formulas.

The 25 fixtures remain a pinned, narrow compatibility gate, not full upstream
conformance. Broader source forms, methods/loops beyond the scoped rules, quantitative
permissions, solver theories, and wrapper conformance remain separate gates.

## Next upstream acceptance gate (open)

Add a second, separately pinned ordinary-functional corpus instead of
editing the existing 25 rows. Begin with supported/unsupported pairs for
array index obligations (symbolic indices, with and without proven bounds)
and raw checked loops with explicit invariants and early exits. For each
case pin its upstream source, flags and positive or negative oracle before
claiming acceptance; retain exact locations and witness/feasibility labels.
Then extend permissions and quantifiers beyond the narrow current rules and
check the standalone wrapper on selected functional cases. No full upstream
suite or backend-equivalence claim follows from this first matrix.
