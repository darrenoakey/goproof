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

## 2c. Frontend: interfaces

Done in `f8902a9`: `Convert`, the operand of `x.(T)`, `==` with an interface on either
side, `Several` and `Through`. Both hooks are connected.

- **Do not add `interface` to `flowImportable`** while `absTypes` numbers the heads of
  types per `feCheck`: two packages in one run would number them twice, and the facts
  contradict each other. `raw_abs_hooks_test.go` guards it.

## 2d. Go statements and type values

- **Frontend, `writes` in `raw_fe_lower.go`.** `*ast.GoStmt` says that nothing is known,
  so a loop with a `go` in it is refused. Please ask `feLowerings.Writes["stmt:go"]`, as
  for a `feStmt`, and go on into the call: its arguments may contain others. A `go`
  assigns no variable.
- **Frontend, `calls` in `raw_fe_call.go`.** It counts the call of a `go` statement, so
  `reaches` finds cycles that Viper does not have (`MethodCheck.scala:66` and `:277`), and
  `ends` would ask for a smaller measure. Please leave out the call itself, not calls in
  its arguments. Until then `absLeadsBack` refuses a file where it matters.
- **Frontend, a type as a value.** `typeOf(i) == T` without `type[..]` is allowed
  (`ExprTyping.scala:148`). `typeOperand` refuses it. If an identifier that names a type
  gets the type `feSort` there and the key `name:type` in lowering, I register the value.
  It is in three files, `features/domains/implements-interface-simple02` and two others.
- **Flow.** A call in the arguments, as in `go sum(squareAndDouble(x))`
  (`go_routines/go-routines1:96`), runs before the statement. The rewriting leaves it
  where it is, and the function is refused.

## 2e. The parameters of a function literal (review T65)

- **Frontend, `holds` in `raw_fe_ghost.go`.** `x := func f(s seq[int]) {}` in actual code is
  a `type_error` at `s` (`GhostWellDef.scala:206`), and passes here unless the body has a
  `return` with a value. In the case for `func`, after `lit := ..`:

  ```go
  if !s.within[e] {
      ok = s.signatureHolds(&ast.FuncDecl{Name: ast.NewIdent("(literal)"), Type: lit.typ}) && ok
      return s.statement(lit.body) && ok
  }
  ```

  `signatureHolds` runs once for each `fn.Type`, and the declaration that `absLiteral`
  makes has the same one, so a `return` does not report it again. In ghost code any type
  may stand there, so the loop over the lists stays for that case.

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
