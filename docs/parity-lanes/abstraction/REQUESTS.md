# Requests of the abstraction lane

For `F/raw_abs_store.go`, `raw_abs_fold.go`, `raw_abs_proof.go` and `raw_abs_lower.go`. They are
written, not compiled: they use names below that have no source yet.

## 1. Heap: `absCells`

Connected: `absLocations = heapCells{}` (`a44a781`). The interface and its meaning are
in `raw_abs_fold.go`. Constant amounts are read by `absFraction`, not by the cells.
Open, in `raw_heap_cells.go`:

- `exhale` assumes the facts of the new store before it checks the goals. With an
  amount `p` of unknown sign and 1 held, `held <= 1` afterwards gives `0 <= p`, which is
  one of the goals. Not reachable from this lane, whose amounts are never negative.
  Check first, then assume.
- `held` in `exhale` is declared and not used, which does not build.

## 2. Frontend

The hooks, `close`, calls of a value of predicate type and `covers` are done
(`62b88cd`, `9d0e2c3`, `19f877c`).

**Not in `Members` yet: `implements` and `interface`.** Their proofs are not all
generated, so please keep refusing such files at lowering. Missing here: written
proofs, proofs for pure methods, the interface's own predicates in contracts, and
the checks of the contracts themselves. A call through an interface has no
`Function` to depend on, so it must stay refused too.

## 2b. Frontend: the state statements

Typing of the statements and of `old` stays yours. `raw_abs_state.go` registers their
lowering, and typing and lowering of `form:asserting`. One change is needed: `old`
with a label needs a key of its own, since the lowering of plain `old` is yours. In
`feExprStem`, an `old` with `Extra` set gives `form:old[]`, and `feCore` has that key.

## 2c. Frontend: interface values

`raw_abs_value.go` is written against `feLowering.Convert`, which has no source yet, so
this lane does not build before it does. `Convert["interface"]` gives a value that is
converted already back unchanged. Needed besides:

- **`x.(T)`.** `typeOperand` has no case for `*ast.TypeAssertExpr`. Please type `x.X`
  there; the rule `assert type` types `x.Type` itself.
- **`v == i`** with the interface on the right only has the key of `v`. Please give
  `bin:==`, `bin:!=`, `bin:===` and `bin:!==` the kind `interface` if either side is one.
- **`v, ok := x.(T)`.** The rewriting refuses it (`raw_flow_rewrite.go`, `results`). A
  handler for several values would do, for example
  `feLowering.Several map[string]func(r *jumpRun, e ast.Expr, s jumpState) ([]any, jumpState)`.
  `absRun.safeAssertion` gives both values and changes no state.

## 2d. Frontend: calls through an interface

Until this is in, `bound` refuses such a call ("a method without a declaration").
`absThrough` in `raw_abs_call.go` evaluates the receiver, checks that it is not nil
(F38), and adds the dependencies. In `raw_fe_call.go`:

- `bound`, `n.kind == "method"` and `n.fn.Recv == nil`: instead of the refusal, bind the
  parameters only, with
  `in, ok = absThrough(r, x, n, s, in)` first. To keep your branch free of my names, a
  field of `feLowering` will do:
  `Through func(r *jumpRun, x *ast.CallExpr, n *feEntity, s, in jumpState) (jumpState, bool)`.
- `call`, `r.deps[l.c.functionName(n.fn)]`: not for such a method. Without a receiver the
  name is that of a function of the package.
- `pureCall`: keep refusing it. Pure methods of interfaces come next.

## 3. Integrator

### Open: labels, and what a refute counts

- **Labels.** `F/raw_jump_exec.go`, reason: `old[L](e)` needs the stores at `L`. In
  `case *ast.LabeledStmt`, first:
  `if r.lowering != nil { s = r.lowering.label(r, x.Label.Name, s) }`, and in
  `jumpLowering`: `label(r *jumpRun, name string, s jumpState) jumpState`.
  `feLowered` has the method in `raw_abs_state.go`.
- **`refute`.** Silver counts only a failure of its own `assert`
  (`RefutePlugin.scala`, `case AssertFailed`). A precondition of a pure function that
  fails inside the assertion is another error, and stays one. So in `check`, while
  `r.refuting != 0`, a point whose reason is neither `assertion` nor an `assert_error`
  should stop the run instead of counting as a way to fail.
- **Two errors in one function.** `proveLoops` reports one failure. Gobra reports
  every failing `refute` besides other errors, so such a file disagrees.

### Settled

`refute` (`72543bf`), terms, definitions inside terms, error ids and sites
(`46e58d9`, `f75ff7c`); `assert` keeps the stores, `read`, dependencies (`7476fe9`);
`finish` (`d49f688`).

One difference to know of: `absBoxed.fresh` refuses instead of giving an arbitrary
value of the same type. It is an interface value with a known dynamic type, and a
loop may assign one with another. When interface variables get values, their
`fresh` must give an unknown dynamic type.
