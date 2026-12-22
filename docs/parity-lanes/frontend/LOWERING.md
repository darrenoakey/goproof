# The shared entry point

Status: design, with signatures fixed. `F` is `internal/nativegobra/front`.
Nothing here has been compiled.

## The obstacle

`LoadGobraSnapshot` looks at the tokens of the whole file and hands the file to
one of about a dozen loaders (`rawSliceStart`, `rawJumpStart`, `rawPermStart`,
`hasRawArrayType`, ...). Each loader has its own scanner, checks and lowering,
and refuses every token that it does not know. So a file with a slice and a
predicate has no loader, however well each one is supported alone. Clauses are
cut out of the text and the rest goes to Go's parser, which cannot read
`seq[int]{1}`, `match`, `x # m` or `ghost var x int`.

## The path of a file

1. The present loaders keep the first try. What they decide does not change.
2. If they refuse a file, it is parsed once by one Gobra parser, checked once by
   one checker and run once by one executor. In each of the last two, a construct
   goes to the lane that registered it, wherever in a function it occurs.
3. A construct nobody registered refuses the file with its position. A file with
   both type errors and a refused construct is refused: its list of errors might
   not be complete.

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

## Lowering: `F/raw_fe_lower.go`

The executor is the integrator's `jumpRun`. It keeps paths, loops, jumps, blocks
and calls. Lanes add only what a construct means:

```go
type feLowering struct {
	// Values gives a sliceInt, a sliceBool, or the lane's own immutable value.
	Values map[string]func(r *jumpRun, e ast.Expr, s jumpState) any
	// Stmts runs one statement and hands on each state that follows it.
	Stmts map[string]func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState))
	// Inhale and Exhale are for assertions that are more than a Boolean, such as
	// acc and predicate instances. Exhale records its points with r.check.
	Inhale map[string]func(r *jumpRun, e ast.Expr, s jumpState) jumpState
	Exhale map[string]func(r *jumpRun, e ast.Expr, s jumpState, reason string, at token.Position) (jumpState, bool)
	// Fresh is an arbitrary value of a type, by feType.Kind; Zero its zero value.
	Fresh map[string]func(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState)
	Zero  map[string]func(r *jumpRun, t *feType) any
}
func feAddLowering(lane string, l feLowering)
func (r *jumpRun) value(e ast.Expr, s jumpState) any // exists; asks Values first
```

- **State.** `jumpState` gets one more map, `more map[string]any`: variables that
  are neither integers nor Booleans, and one store per lane under `heap:`, `abs:`,
  `coll:`. Values in it are never changed in place. `within` keeps the stores.
- **Meeting in one function.** The executor evaluates `&&`, `==>` and `?:`
  itself and hands each conjunct to `Inhale` or `Exhale` from left to right, so
  `acc(p) && s[*p] in m` passes through heap, then collections. An assertion with
  no entry there is a value and goes through `Values` and `r.check`.
- **Well-definedness.** A value that can fail (an index, a division, a read
  without permission, the precondition of a pure function) records its obligation
  with `r.check` under the facts of its own path, before the value is used.
- **Out.** The result is the existing `Function` with `Loops` set to a
  `LoopVerification` of `Obligation` and `Query`. No new prover form is needed. An
  uninterpreted application is an atom, and its congruence facts are added like
  `jumpRun.meaning` adds quotients.

## What stays with whom

The parser, the registries, and the core entries (integers, Booleans, constants,
strings, structs, ADTs, domains, pure functions, closures) are this lane's.
`collections` registers typing and lowering of its types, `heap` of `acc`,
pointers, arrays, slices and records, `abstraction` of `fold`, `unfold`,
`unfolding`, wands, interfaces, channels and `critical`. Until a lane registers
a key, a file that uses it stays undecided. The hooks in `raw_jump_exec.go` and
the call from `LoadGobraPackage` are the integrator's, requested in
`docs/parity-lanes/frontend/REQUESTS.md`.
