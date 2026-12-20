# Raw ghost locals and mathematical scalar loop invariants

The unchanged Gobra v26.09 `loops-ghost-simple1.gobra` now matches the strict
corpus. Its oracle is the upstream regression convention (an annotation-free
file is expected to verify); we did not execute the upstream JVM backend.

```gobra
func foo() {
  ghost var n int
  invariant n == 0
	for i := 0; i < 64; i++ { }
}
```

The fixture has **no `--overflow` flag**. Pinned Gobra defaults overflow
checking to false and encodes `int` as Viper's mathematical `Int`, so the
native runner lowers this mode with exact, unbounded integer arithmetic and
proves it only with the exact linear backend. The result reason says "no Go
overflow guarantee": a proof here is a statement about Gobra's default
semantics, not about Go's wrapping machine integers.

## What is proved

The loop uses the same induction/cut principle as the annotated Go loops in
`front/loop.go`: establishment in the entry state, an arbitrary head state
in which each assigned variable is a fresh (here unbounded) input, preservation
across the body and post statement, and exit with the condition false. The
head assumption stays local to the loop path, so an unsatisfiable or false
invariant cannot make goals vacuous. A failed goal that depends on the cut is
reported `unknown`, not as a source counterexample. The pinned fixture yields
two real goals (establishment and preservation of `n == 0` at line 8); the
`ghost var` declaration gives `n` the zero value and is never havocked
because no statement may assign it.

## Ghost isolation

A ghost local may be read only by `invariant` clauses. Any executable mention
(loop guard, `if` condition, assignment target or right-hand side, or another
ghost initializer) is refused, so ghost state cannot reach executable guards,
values or frames. A `ghost var` initializer may read executable values.

## Accepted shape (everything else is `unsupported`)

- ordinary functions with `int`/`bool` parameters, no results, no contracts or
  body assertions;
- `ghost var x T [= e]`, single `var` declarations with an explicit `int` or
  `bool` type, `=`, `:=`, `+=`, `-=`, `*=`, `++`, `--`, `if`/`else` and empty
  returns;
- three-clause or condition-only `for` loops, optionally directly preceded by
  standalone `invariant e` lines over comparisons and Boolean connectives.

Refused: `--overflow`/`--int32` with ghost code, `decreases`, calls,
conversions, `/` and `%` (Go truncating division is not modeled here),
narrow machine integer types, ghost statements other than `ghost var`,
arithmetic in invariants, heap or uninterpreted bitwise syntax.

## Evidence

`internal/nativegobra/raw_ghost_loop_test.go` checks the pinned bytes and goal
inventory, a false ghost invariant (`counterexample`, establishment),
a bounded counter invariant (proved), a weak non-inductive invariant
(`unknown`, preservation from the cut), mathematical `x < x + 1` (proved; a
64-bit machine model would wrap), a ghost initializer refuted with a
mathematical abstract model, and each refusal above. There is no stable
release or general Gobra/Viper compatibility claim.
