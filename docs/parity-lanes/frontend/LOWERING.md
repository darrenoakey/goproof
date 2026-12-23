# The shared entry point

Status: accepted by the integrator with the changes in `../INTEGRATION.md`, which
are included here. `F` is `internal/nativegobra/front`. Nothing has been compiled.

## The obstacle

`LoadGobraSnapshot` looks at the tokens of the whole file and hands the file to
one of about a dozen loaders (`rawSliceStart`, `rawJumpStart`, `rawPermStart`,
`hasRawArrayType`, ...). Each loader has its own scanner, checks and lowering,
and refuses every token that it does not know. So a file with a slice and a
predicate has no loader, however well each one is supported alone. Clauses are
cut out of the text and the rest goes to Go's parser, which cannot read
`seq[int]{1}`, `match`, `x # m` or `ghost var x int`.

## The path of a file

1. The present loaders keep the first try. What they decide does not change. That
   holds for their type errors too, but such errors are final only if the loader
   understood the whole file: one that meets a construct it does not know returns
   a refusal, never the errors it has found so far, and the file goes on to step 2.
2. If they refuse a file, it is parsed once by one Gobra parser, checked once by
   one checker and run once by one executor. In each of the last two, a construct
   goes to the lane that registered it, wherever in a function it occurs.
3. A construct nobody registered refuses the file with its position. A file with
   both type errors and a refused construct is refused: its list of errors might
   not be complete.

**Why no unregistered node can slip through.** Upstream checks a node only if its
children are well-defined, so the checker also skips nodes. The refusal does not
depend on what is checked. Before any check, `feAdmit` walks the whole tree with
`feWalk`, dead code and unused functions included, and refuses each node whose
construct has no entry. `feWalk` has no default case: a node type it does not
list is a refusal. Where the key needs the kind of an operand, the check of that
node refuses. It is skipped only if a child has a reported error, and then
upstream skips it as well. The executor refuses again: a node without an entry
in the lowering stops the function.

## Syntax: `F/raw_fe_ast.go`, `F/raw_fe_parse.go`

The parser covers the whole grammar of v26.09, so lanes write no scanner. It
returns `go/ast` nodes with exact source positions wherever Go has the node.
Existing code over `ast.Expr` and `ast.Stmt` can be used on them. What Go lacks is
one of two nodes:

```go
type feForm struct {      // an expression or type; it is an ast.Expr
	ast.BadExpr           // From and To: the extent
	Op    string          // the keyword or operator: "==>", "?:", "forall", "old", "acc", "seq", "#", "unfolding"
	Args  []ast.Expr      // operands in source order
	Type  ast.Expr        // none[T], type[T], gpointer[T]
	Vars  []*ast.Field    // bound variables
	Extra any             // triggers, match clauses, ADT and domain clauses
}
type feStmt struct {      // it is an ast.Stmt
	ast.BadStmt
	Op    string          // "fold", "unfold", "assert", "inhale", "apply", "match", "outline", "ghost", ...
	Args  []ast.Expr
	Body  []ast.Stmt
	Extra any
}
func parseGobra(fset *token.FileSet, name string, src []byte) (*feFile, error)
func feWalk(n ast.Node, visit func(ast.Node) bool) // ast.Inspect panics on the two new nodes
```

`feFile` has the `*ast.File` and, per function and per loop, the clauses as
`jumpClause{kind, pos, parts}`: `==>` stays inside the one part as a `feForm`.

## Typing: `F/raw_fe_check.go`

```go
type feType struct {      // compared with feSame, never with ==
	Kind string           // "int", "uint8", "bool", "perm", "slice", "seq", "pointer", "gpointer", "named", ...
	Elem, Key *feType
	Len  *big.Int
	Decl *feDecl          // the declaration of a named type
	// parameters, results and fields: see the source
}
type feTyping struct {
	Types map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType
	Exprs map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType
	Stmts map[string]func(c *feCheck, sc *feScope, st ast.Stmt)
}
func feAddTyping(lane string, t feTyping)                     // from init; a key taken twice panics
func (c *feCheck) report(p token.Pos, format string, a ...any) // a Gobra type error, at its site
func (c *feCheck) refuse(p token.Pos, format string, a ...any) // outside what is modelled
func (c *feCheck) typeOf(e ast.Expr) *feType                   // recorded for the lowering
```

A key names the construct and, if its meaning depends on an operand, the kind of
the first operand after reducing named types: `form:unfolding`, `index:seq`,
`call:len:dict`, `bin:++:seq`, `sel:pointer`, `stmt:fold`, `type:seq`,
`lit:seq`. The most specific key wins. Handlers return `feInvalid` after a report
and `feUnknown` after a refusal; both silence what depends on them. Errors are
the existing `RawTypeErrors` and `RawTypeDiagnostic`.

**Names looked up last.** Constructors of ADTs and functions of domains go through `Late`, not
`Names`. `lookup` asks for them after locals, the package and imports with a dot, and another
member of that name is no duplicate (`collectLate`). `c.pkg` has both tables, as an import sees
them; `feEntity.late` tells them apart. Refused: the use of a constructor name that two types
declare, a domain function with the name of a function, a predicate or another domain function,
and a constructor behind another member where a type is expected.

## Lowering: `F/raw_fe_lower.go`

The executor is the integrator's `jumpRun`. It keeps paths, loops, jumps, blocks
and frames. Lanes add what a construct means, with `feAddLowering(lane,
feLowering{..})`. The fields are in the source; these are the rules:

- `Values`, `Stmts`, `Inhale` and `Exhale` use the keys of the typing registry:
  `stem:kind` of the first operand, then `stem`. A conversion is
  `call:conversion:KIND` of its target, a literal `lit:KIND`, a call of a predicate
  `call:pred`, and `acc` of one `form:acc:pred`. `&T{..}` is `un:&lit:KIND` when it is lowered, and
  never `un:&`; for typing both are `un:&`.
- `Exhale(r, e, read, s, reason, at)` reads values in `read` and takes permissions
  out of `s`. For a conjunction, the facts of the left side are in `read` on the right.
- `Fresh` and `Zero` go by `feType.Kind`. Integers of every type and `bool` are the
  executor's, see "Integers" below. Permissions and strings have no meaning until a lane
  registers one.
- `Values["constant:KIND"]` gives the value of a named constant that is neither an integer
  nor a Boolean.
- `Members` and `Functions`: predicates, implementation proofs, interface types
  (`"interface"`) and shared variables (`"@"`) refuse a file until a lane names
  them, because the checks that they need would be missing from the result.
- `feTypeOf(r, e)`, `feConstOf(r, e)` and `r.resolved(node)` read what the checker
  found out. A node that was not checked has the type `feUnknown` and is refused. A
  pass that makes new nodes has the result checked again.

- **State.** Variables of other types are in `jumpState.values`, and what is not a
  variable, such as the heap, in `jumpState.stores`, one per lane. Both are
  immutable. Equal `key()` must mean equal in every execution.
- **Facts** that integers and Booleans cannot express are `*logic.Term`, held in a
  `sliceBool` atom by the integrator's bridge (`raw_jump_terms.go`).
- **Meeting in one function.** The executor evaluates `&&`, `==>` and `?:`
  itself and hands each conjunct to `Inhale` or `Exhale` from left to right, so
  `acc(p) && s[*p] in m` passes through heap, then collections. An assertion with
  no entry there is a value and goes through `Values` and `r.check`.
- **Well-definedness.** A value that can fail (an index, a division, a read
  without permission, the precondition of a pure function) records its obligation
  with `r.check` under the facts of its own path, before the value is used.
- **Out.** The result is the existing `Function` with `Loops` set to a
  `LoopVerification` of `Obligation`. An obligation with a term goes to
  `smt.Check` in the second form that the integrator adds; any other keeps `Query`.
- **Loops** with an invariant are refused while the state has a value or a store,
  until framing exists.

## What is final

Changes to these are announced to every lane first: `feType` and its kinds,
`feSame`, `feMergeType`, `feAssignable`, `feComparable`, `feGhostComparable`,
`feConvertible`; `feAddTyping`, `feTyping` and the key functions; `report`,
`refuse`, `typeOf`, `context`, `record`, `define` and `declare` of `feCheck`;
`feConstInt`, `fePureExpr`; `feAddLowering`, `feLowering`, `feTypeOf`, `feConstOf`
and `resolved`. Everything else may change.

**Names.** `uniqueLocals` runs between checking and lowering and gives each local
of a function a name of its own, so a hidden variable is never overwritten. A lane
that declares names does so with `define` or `declare`, and reads `id.Name` only
when it lowers.

**Order of assignment.** Gobra assigns several results one after the other. A
return whose operand reads a result that an earlier operand is assigned to is
refused (F21). Several values in one `:=`, `var` or `=` are refused by the executor.

**Calls** (`F/raw_fe_call.go`). A call that is not pure is a whole statement or the
one value of an assignment; if its results are used otherwise, `r.resolved(call)` is
a `feTargets`, the variables that take them. It takes `requires` out of the state,
gets any results and assumes `ensures`, with `old` the state of the call. A pure call
is its body with the arguments put in, or an unknown function if the body is not
visible. Each function has the checks of its contract first. A caller depends on the
callee and drops the points that only ask whether a clause has a value: those with
the site `contract_not_well_formed`, and the `requires` of a pure function called in a
clause. So a lane's `Exhale` names what it demands with the reason that it is given,
never with that site. `CycleRule` is set for functions that are not
pure.

**A pure function that calls itself** has no `CycleRule` and is not among its own
`Dependencies`. It is proved by induction over its measure instead. At each inner call,
under the conditions that lead there, two points are recorded: the measure is smaller
than at the function's entry, from a bound of zero, and `requires` holds. What `ensures`
says of the inner call is known only under both, so a function whose measure does not
decrease learns nothing from itself, and is refuted. `inductive` says which functions
qualify; a call in the contract, under a quantifier or in a match, a measure with `_` or
`if`, and a circle through another function are refused. A caller depends on it as on any
callee, gets the value as an unknown function with `ensures`, and the body put in once;
calls inside that body stay unknown, which `r.incomplete` tells the queries.

**A call through an interface** goes to `feLowering.Through`, which binds the receiver,
checks it and adds the dependencies. For termination such a call may run every declared
method of its name, so a way back to a function with a measure is seen, also through
others, and refused. Pure methods of interfaces are refused.

**A value for a place of another type** is converted by the core before a handler sees it:
for variables, results, arguments and returns, and for `x.f = y`, where the handler gets
an assignment of a name `$converted`. `Several` gives the values of `v, ok := e`.

**Refused in calls:** pure functions that call each other in a circle, those that read
memory and are recursive or have no visible body,
variadic parameters, a receiver that Go would dereference or take the address of,
promoted methods, and an argument of another form than the parameter (`nil` for a
pointer, an integer for a permission). A call that is not pure inside an expression
is refused until the flow lane's rewriting is merged.

**Not lowered by the core:** floats and strings.

**Forms of other kinds.** `c ? a : b` of a collection, an ADT, a pointer, an interface or a
slice is `Ite` of the two terms (`oneOf`), each evaluated under its own condition. Both sides
must have the type of the whole, or be `nil`: a permission beside `1/2` is refused, as the
second would be read as an integer. `old(e)` of any type but an assertion is `e` with the
stores of the entry. `===` of slices compares the headers. Of pointers it is still refused:
for a type of size zero Gobra knows nothing (T54). A literal in the place of a permission is
the heap lane's.

## Integers

Read in Gobra d2c5af5, not run. Without `--overflow` all integer types are one:

- `IntEncoding.typ` (`:40-46`) gives Viper's `Int` for every `in.IntT`, whatever its kind
  (`TypePatterns.scala:79-82`). No rule there reads the kind.
- `TypeBounds` is read in `Assignability`, `ExprTyping`, `TypeComponentImpl` and
  `OverflowChecksTransform` only. The last runs only with `checkOverflows`
  (`Gobra.scala:353`), and `loadSharedPackage` refuses `--overflow` and `--int32`;
  `InFileIncludes` refuses them in a file.
- Bound variables get their type and no range (`Desugar.scala:4798-4815`).

So `feScalar` is `"int"` for all of them. Its callers:

| Caller | With a sized integer |
|---|---|
| `raw_fe_lower.go` `fresh`, `zero` | an integer without a range; zero is 0 |
| `value`: `kind` | names, `+ - *`, comparisons: as for `int`. `==` of two integers goes by the kind of the left side, which the typing made that of the right |
| `value`: result of a call, and `context` | the test asks whether the place is one for integers. `int8` for `int` cannot come here, it is a type error. A permission or an interface still stops |
| `value`: conversion | `T(x)` is `x` (`TypeEncoding.scala:252`), also if `x` is out of the range of `T`. From a float, permission or string: `feScalar` is empty, refused as before |
| `value`: constants | a constant outside the range of its type is a type error (`bounded`). `/` and `%` truncate, as `goIntDiv` and `goIntMod` do |
| `inhale`, `exhale`, `readOnly`, `pureCall` on `requires`, `thQuantifier` on its body | ask for `"bool"` only: no change |
| `raw_fe_call.go` `feSameForm` | one integer type for another is the same value. For an interface the other side is empty, so `Convert` gets the static type |
| `smaller`, loop measures in `raw_fe_load.go` | the order on `Int`, which needs a lower bound that is shown. `decreases n` with `n uint` fails without `0 <= n`, as upstream |
| `pureCall`: result | an integer; the term for a function without a body has the type of its arguments in no name, and needs none: the function has one signature |
| `raw_flow_shared.go` `typed` | copies the type that the place asks for, by the rule of `value` |
| `raw_heap_cells.go` cell sort | `Int`. Pointers to `int8` and to `int` may be equal in Viper too, where a field is chosen by the Viper type. Nothing is concluded from two integer types |
| `raw_heap_lower.go`, `raw_ty_lower.go` `+=`, `++` | without wrapping round |
| `raw_ty_lower_value.go` leaves, built, zero, fresh | one scalar of sort `Int` |
| `raw_ty_lower_value.go` `sequence` | `seq(a)` of an array of sized integers has a term now; `collSort` had one sort for all before |
| `raw_abs_value.go` `sortOf` | the sort is `Int`, but the functions into and out of an interface, and the type itself, go by `absTypeKey`. That keeps `int8` and `int` apart and has `rune` as `int32`, `byte` as `uint8`, as `TypeComponentImpl.scala:59-65` |
| `raw_th_quantifier.go` `thBound` | a number without a range, as upstream |
| `raw_th_adt.go` `thZero`; `raw_th_domain.go` `refuse` | 0; a placeholder after a refusal |

`thPlain` does not ask `feScalar` and still refuses a sized integer in a field of an ADT or
in a domain function. Its reason, that a counterexample could leave the range, does not
hold for Gobra without `--overflow`; the change is the solver lane's.

**Bit operations.** Gobra computes them only in the declaration of a constant
(`Desugar.scala:559-568`). In code `&`, `|`, `^`, `&^`, `<<`, `>>` and `^x` are functions
without a body (`IntEncoding.scala:108-198`), also of literals: `assert 1 | 2 == 3` fails.
`constInCode` therefore knows no value for an expression with one of them, and `feConstOf`
goes by it. `constInt` stays what the type checker uses. `raw_fe_bits.go` has the functions;
a shift asks that its count is not negative (`shift_precondition_error`). `x op= e` is
`x = x op e` there for every operator but `+=` and `-=` of integers (`withoutOperator`).

## What stays with whom

The parser, the registries, and the core entries (integers, Booleans, constants,
strings, structs, ADTs, domains, pure functions, closures) are this lane's.
`collections` registers typing and lowering of its types, `heap` of `acc`,
pointers, arrays, slices and records, `abstraction` of `fold`, `unfold`,
`unfolding`, wands, interfaces, channels and `critical`. Until a lane registers
a key, a file that uses it stays undecided. The hooks in `raw_jump_exec.go` and
the call from `LoadGobraPackage` are the integrator's, requested in
`docs/parity-lanes/frontend/REQUESTS.md`.
