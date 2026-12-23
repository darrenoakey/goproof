# Cross review of lane/flow, `a3c1019..10efe61`

By the solver lane, from reading only: nothing was compiled or run, so each program below is a
prediction. Read: every `.go` file of the range. For calls through an interface also `raw_fe_call.go`,
`raw_abs_call.go`, `raw_abs_proof.go` and `dependencies.go` as they are in `native-parity-next` at `d005a36`,
where the `Through` hook is connected.

| | Severity | Where | State |
|---|---|---|---|
| Y1 | low: Go may panic where the proof says it does not; the verdict is Gobra's | `steady`, `/` and `%` | open |
| Y2 | low: a weaker control, and a possible false alarm | `survey_compare.go`, functions of an imported file of the same name | open |
| Y3 | low: a wrong sentence in the report | `package.go`, the reason of `contract-only` | open |

No finding gives a false proof by Gobra's meaning, or a wrong exit status.

## Y1. `steady` accepts operators that can fail

`raw_flow_rewrite.go`, `steady`: every `BinaryExpr` counts as having the same value before and after a call. For
`/` and `%` that holds of the value, but not of whether there is one.

    ensures z != 0
    func g(z int) (r map[int]int) {
        invariant true
        for z == 0 {
        }
        return nil
    }

    func f(z int) {
        v, ok := g(z)[10 / z]
    }

The call runs first and its `ensures` proves the divisor. So does Gobra, and `f` is proved in both (natively
once a lane gives maps a meaning; today it is refused). Go orders the call but not the division, so it may divide
first and panic for `z == 0`. SEMANTICS.md refuses the same doubt for a read of memory.

*Fix, if Go's behaviour is to count:* `steady` is false for `/` and `%` unless the divisor is a literal other than 0.
`hoist` of a `BinaryExpr` has the same case, `g(z) + 10 / z`, and it is older than this range. It should be decided
for both at once. As a matter of parity alone nothing has to change.

## Y2. An imported function counts as one of the file

`survey_compare.go`, `classify` and `provedOver`, tell the functions of the file from imported ones by the base name. The
range excludes `contract-only`, which is right, but an imported function that is *used* has the status `proved`
and still counts. The corpus has such a pair: `issues/000351/pkg2/f.gobra` imports `issues/000351/pkg/f.gobra`. Neither has a
function, so nothing goes wrong there today; I found no other pair by a text search.

- *Left-out members are missed.* `own` is meant to show that native listed every member that needs a proof. With

      // p/f.gobra                      // q/f.gobra
      package p                         package q
      import "q"
      func a() { q.Used() }             func Used() {}
      func b() { assert false }

  a native that silently left out `b` would list `a` and `q.Used`, `own` is 2, `declared` is 2, and the file agrees or
  is a plain disagreement instead of `members-left-out`. This needs a second mistake in native. It is the
  mistake that this check exists for.
- *A false alarm.* `provedOver` looks up the line of an imported function in the source of the verified file. If both
  files have `func f` on one line, and the verified one is refuted there as annotated, the proved import
  makes the run a "false proof".

*Fix:* the report has `package` for each function, and its value for an import is the import's clause. That is not enough if
both clauses are equal, so `packageFunction` should say `imported` itself, and `nativeFunction` read it. `contract-only`
then needs no case of its own.

## Y3. "nothing calls it"

`package.go`: the reason of every `contract-only` function is "nothing calls it: its contract was checked, its body was not".

    package q
    func B() {}
    func A() { B() }      // main calls neither

`B` is reported so, although `A` calls it. What is true: no function whose body was checked calls it. *Fix:* "no checked body
calls it".

## What was asked, and holds

**Order in `operands`.**
- A name that a hoisted call or closure could assign is in memory: a closure may capture shared variables only
  (`raw_abs_closure.go`, `captured`), and `inMemory` asks for just that. Results and parameters that are not
  shared cannot change in a call.
- The map itself may be changed by a call in the key. The lookup comes after both in Go, Gobra and here.
- Selectors, elements, calls, `?:` and all forms of ghost code are not steady, so they refuse beside a call.
- `&&` and `||` with a call on the right refuse in `hoist` already.

**`v, ok =`.**
- *A name on both sides,* `v, ok = m[v]`: `severalStatement` has both values before it sets a variable, and with
  new names the lookup comes before the assignments. `x, x = m[k]` ends with the second value, as in Go.
- *Places in memory* get their values from new names, from left to right, as `Desugar.scala:2078-2130`. An old shared
  variable in a `:=` is assigned, not declared (`declares`). Places that are no variables refuse.
- *Blank names* are skipped, or go to a further new name. The lookup is evaluated in either case.
- *Types.* The new names have the types of the two values. A place in memory of another form refuses (`place`), a
  plain variable is converted by the executor, and a conversion to an interface asks for its proof there.
- *Loop heads.* `loopWrites` runs on the rewritten tree. It has `v` and `ok` from the one statement, also with
  parentheses, and from the single assignments otherwise. Post statements and initializers with several
  statements are blocks, which it walks. New names are not known at the head.

**Calls through an interface,** with `Through` connected.
- *Dependencies.* `absThrough` adds the contract in the interface and every proof for that method. A proof depends on the
  implementation. So a wrong body blocks the caller. If the implementation is imported, `needed` finds it
  through the generated proof, which is in `p.Functions` by then, and checks it whole.
- *Cycles.* Caller, proof and implementation are one cycle for the prover, and all three have the `CycleRule`.
- *Termination.* A caller with a measure fails at a method without one (`ends`). A method with one is refused by
  `absThrough`. `reaches` follows a call to every method of that name in all packages, since the checkers share
  `methods`.
- *Elsewhere.* Pure methods, `defer`, `go` and conditions of loops refuse. Interfaces in an imported package
  refuse the file (`importable`).
- The test of the missing hook sets `Through` to nil itself, so it stays right after the merge.

**`ContractOnly = !whole[name]`** cannot become wrong later.
- `whole` changes only in the first loop, before the `add` of that name, and `add` does not change it.
- Functions of the second loop have the contract only. A contract can use pure functions, and all of those are whole.
- If a function relied on one that is not whole after all, the last loop of `needed` refuses the file.
- If lowering fails, the function is in `Outside` as needed, and the package is undecided.

**`contract-only` hides nothing.** Only the outcome `proved` gets the name. A refuted or undecided contract keeps its status and
counts in `missing`, so the exit status is 2. A caller cannot rest on one, see above. In the survey such a function
neither stands in for one of the file nor contradicts a proof.

**CLEARED at `10efe61`.** Y1 to Y3 are open and block nothing.
