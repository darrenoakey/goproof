# Control flow and packages: what Gobra v26.09 does

`D` is `frontend/Desugar.scala`, `T` is `frontend/info/implementation/typing/StmtTyping.scala`,
`P` is `frontend/PackageResolver.scala`, below `upstream/gobra-d2c5af5/src/main/scala/viper/gobra`;
`S` is `upstream/silver-f02e701/src/main/scala/viper/silver`. Read from the source; Gobra was not run.
"Refused" means undecided here. Where Gobra's order of assignment gives another result than
Go's, the statement is refused.

**Calls in expressions** run first, from left to right, arguments before the call; the
expression uses their results. `&&` and `||` run the right one only if needed (`D:2802`). A call there,
or in the condition of a loop, is refused. Go orders the calls but not
a division beside one: in `g(z) + 10 / z` or `m[g(z)][10 / z]` it may divide first and panic, where Gobra runs `g` first and
may use its `ensures` for `z != 0`. The verdict here is Gobra's.

**`v, ok := e`** (`D:2078-2130`) for `m[k]` of a map or a dictionary, `<-c` and `x.(T)`: both values are computed, then assigned from left to
right; a key that is not there or a wrong type gives the zero value. Calls in the operands run before, from left to right.
Go orders calls, but not a read of memory in one operand and a call in the other (`n[f()]` with a shared `n`): refused. So is
a place that is not a variable, as with `x, y = f()`.

**A call of an interface's method** runs like any other. What it relies on, the contract in the interface and a proof for each
type that is used as one, is for `feLowering.Through` to add; without that hook the rewriting refuses the call. Deferred, it is refused.

**Allocations in expressions**: `new(T)`, `make`, `&T{..}`, and slice and map literals write a statement too (`D:2676`,
`D:2929`, `D:2955`, `D:3267`, `D:3287`), so they run in order with the calls, their values first. The keyed values
of a struct literal run in the order in which the *fields are declared* (`D:3324`); Go takes that of the source. If two of them
are calls or allocations and the orders differ, the literal is refused.

**`return e1, .., en`** (`D:624-645`, `D:1809`): `r1 := e1; ..; rn := en`, *one after the other, without
temporaries*, then a jump to the end (`ControlEncoding.scala:41`). For results `a, b`, `return b, a` gives
`b` the new `a`; Go reads both first. Refused if a value reads a result assigned before
it. `return f()` assigns all results; `return` alone keeps them. **The assignments are inside the
enclosing loops**: each of those forgets the results at its head
(`S/cfg/utility/LoopDetector.scala`, `writtenVariables`), and the values are read with what the loop
holds, not with its frame. The loops' invariants are not checked. Every `ensures` is
checked for each return: `postcondition_error` at the clause. A function with results may fall off its end.

**`x1, .., xn = e1, .., en`** (`D:1713-1733`): `t1 := e1; ..; tn := en; x1 := t1; ..; xn := tn`. So **`a, b = b, a`
swaps, as in Go**. But `i, a[i] = 1, 2` writes `a[1]`, where Go uses the old `i`: with several on the left, only
variables are admitted. `x, y = f()` (`D:2072`) assigns the results in order. Ids: `assignment_error` at
the statement, `precondition_error` at the call.

**`x, y := e1, e2`, `var x, y = e1, e2`** (`D:1755`, `D:1774`): one after the other, *without temporaries*. Refused
if a value reads a variable assigned before it. `var x, y T` gives zero values. `:=` without a new variable is
no error in Gobra (`T:86`).

**`x op= e`** (`D:1735`): `x := x op e`. Bit operations and shifts are functions without a definition
(`translator/encodings/IntEncoding.scala:109`): only equal operands give equal results.

**`if init; c`** (`D:1631`): one block with its `else if` chain. `conditional_error` at the condition.

**`switch init; e {..}`** (`D:1814-1837`, `D:2013`): a block `init; v := e; if v == a1 || v == a2 {..} else if ..` in source order,
`default` last wherever it stands; without `e`, it is `true`. The first case that matches counts, a constant twice is no error.
Gobra assigns `v := e` *before `init` as well* (`D:1820`, `D:1837`): an `e` that may fail is refused after an `init`. So is a call in a
case, since Gobra runs those of all cases first. A case that fails is `conditional_error` at the case, and only if it is reached;
so is an incomparable `==` (`comparison_error`). `case nil` is accepted by the type checker, and then Gobra stops
(`resolution/Enclosing.scala:233`): undecided.
*`break` does not leave the switch* but the enclosing loop, and without one is a type error (`T:313`). Go differs, so a `break` that
leaves a switch in Go is refused, labelled or not. `fallthrough` does not parse. Type errors (`T:100-105`): a second default or a value that cannot
be compared, at `switch`; a case of another type, at `case`; ghost code in value or cases, at `switch`.

**`switch init; i := e.(type) {..}`** (`D:1903-1926`, `D:2025-2070`): likewise, with `typeOf(v) == T` or `v == nil` for each type of a case. In a case of
one type `i := v.(T)`, in one of `nil` or several types `i := v`. In the default Gobra does not declare `i`: a use of it there is refused, and
so is an interface as a case, at which Gobra stops. Written with `v, ok := e.(T)` it would prove more: for that form alone Gobra
knows that types such as `*int` and `*bool` differ. Type errors (`T:107-122`): a second default or an `e` that is no interface, at `switch`; a
type that does not implement the interface, at the type. A type in a case needs its implementation proof, as a conversion does.

**`for i, v := range x with i0`** (`D:1118`, slices and arrays): `c := x; n := len(c)`. If `n == 0`, `i` and `v` are
arbitrary, `i == i0`, and the invariants are only asserted (`invariant_establishment_error`). Otherwise
`i, i0 := 0, 0; v := c[0]`, and a loop while `i0 < n` with more invariants: before the user's
`0 <= i0 <= len(c)` and `i0 < len(c) ==> i0 == i`, after them `i0 < len(c) ==> v === c[i0]`. After the body, and on
`continue`: `i0 += 1; if i0 < n { i = i0; v = c[i] }`. With `=` (`D:1296`), `n == 0` changes no variable. Maps
(`D:1446`, `D:1530`): any key not yet visited; a small part of the map is taken away during the body. Anything else
is a type error at the expression (`T:133`).

**`defer f(e)`** (`D:1871`, `translator/encodings/typeless/DeferEncoding.scala`): evaluates the arguments and sets a flag. After the
body, where every return leads, the calls whose flag is set run once each, in reverse *source* order, before
`ensures`. Not Go's meaning in a loop, nor for two on one line, which run in source order: both refused.
A return assigns its operands *before* these calls, also to a shared result, which is in memory; the results are read from there
after them (`D:624-645`, `D:711-722`: `resultAssignments` follows the `MethodBodySeqn` that the calls belong to).

**`outline (..)`** (`D:1928`, `translator/library/outlines/OutlinesImpl.scala:43`): a method of its own. The body knows only
its `requires`. Around it, it is a call: check `requires`, forget what the body assigns, assume `ensures`. No
return, defer or old inside (`T:185`).

**Global variables** (`D:461`, `D:3590`): shared memory whose initializers run in dependency order and must
establish the package invariants. Refused until `heap` has the memory.

## Recursion

A call checks `requires`, takes new results and assumes `ensures`, in a cycle too. The rule: *if every body
of the cycle meets its contract, assuming the contracts at its calls, then every call that returns
meets its contract.* It is sound only for the **whole cycle**, which is therefore decided together; no member counts
as proved before all are. `ensures false` on `func f() { f() }` is verified, and rightly: no call returns.
A pure function is an axiom for expressions instead: in a cycle without a checked measure it is refused.

A function with `decreases` promises to return. At each call in it, before `requires`
(`S/plugin/standard/termination/transformation/MethodCheck.scala`), `function_termination_error` at the call unless:

- a callee of the same cycle has a smaller measure: `e'` of the callee for the arguments, `e` of the caller *at
  entry*, `e'1 < e1 && 0 <= e1 || e'1 == e1 && ..`. Gobra ends every tuple with one constant
  (`translator/encodings/typeless/TerminationEncoding.scala:81`), and elements of different types never
  compare. So equal tuples fail, a tuple and one that is a prefix of it fail in both directions, and a
  bare `decreases` always fails;
- any other callee has a `decreases`.

Without `decreases` nothing is promised or checked. Measures with `if` or `_` are refused. In a function
with `decreases`, every loop needs one.

## A package without a function to verify

It is **success**: no error is success (`Gobra.scala`). But such a file is not empty. Checked and listed
in the report must be, or the package is undecided: names and types of every member; imports; every constant, used or not
(`D:541`); predicate bodies and contracts of interface methods and of functions without a body, which must be well-formed; implementation
proofs, those that Gobra generates too; global initializers, `initEnsures`, `importRequires`, invariants (`D:3590`);
axioms; in-file options. The package loader can do this for imports and `int` or `bool` constants alone.

## Imports

A path is looked up in the include directories, then in Gobra's stubs, then in `GOPATH/src` (`P:178`); the
first that exists is taken. No include directory is set by default; `##(-I d)` adds one. We do not read `GOPATH`, and refuse
a stub. The default qualifier is the package clause of the imported files, which must agree.

| Defect | id, at the import | Also reported |
|---|---|---|
| no directory, no files, or two package clauses; no qualifier given (`frontend/Parser.scala:428`) | `parser_error` | other `parser_error`s only |
| the same with a qualifier or `.`; or, at any depth, a parse error, a cycle or such a defect in the imported package (`frontend/info/Info.scala:58-120`) | `type_error` | the same of other imports only |
| type error in the imported package (`Info.scala:404`) | `type_error` | type errors of the package itself |

Of an imported package, only signatures, contracts, and bodies of pure functions are typed.
