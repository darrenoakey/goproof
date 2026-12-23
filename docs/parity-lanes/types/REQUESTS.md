# Requests of the types lane

Written against lane/frontend `0bb5884` (merged into `lane/types` at `d6907f8`
and after), with the integrator's answers of this round folded in (§5, §7). Nothing has been compiled. Each item names what the lane depends
on, where it was read, and what it does until the answer comes.

## 1. A method promoted through an embedding — done, the Member hook

**Answered by the integrator; the frontend added the hook** (`2768ada`,
merged into `lane/types` at `30e3668`'s parent): `feTyping.Member func(c, t,
name) (method *feEntity, path []string)`, asked by `raw_fe_walk.go` `method`
when a named type, given without a pointer, declares no method of that name
itself. This lane registers it with the one promotion walk, `tyChains`
(`raw_ty_struct.go`), which also finds a promoted field for `sel`. Two chains
of the shallowest depth give no member; a deeper one is shadowed. Pinned:
`issues/000042-2.gobra` (`x.IncPath()` through `Base`).

**The limit, now refused rather than silent** (the integrator: no silent
difference). `tyChains` is asked about fields alone and methods alone, so
upstream's `union` over both sets (`AdvancedMemberSet.scala:26-40`) is not
modelled: a name that is a promoted field at one depth and a promoted method at
another resolves to the shallower, whichever it is, and at one depth it is a
duplicate. `tyMember` now refuses whenever a promoted field of the name exists
at a depth the method does not beat strictly — at a shallower depth, or at the
same depth through another embedding, which the core's "two members with one
name" does not see since it is of one type (`raw_fe_check.go:393`). The refusal
is at the type's name, as upstream places "type T has member N more than
once"; the hook has no node of the selection. A method that is strictly
shallower than any field of the name is answered, as upstream would. Checked
by a mirror on seven shapes. No pinned file has the case. To model it, `has`
would take both sets and `tyChains` would return the member of the lower rank.

## 2. An unknown struct key is reported at the key — withdrawn, the frontend is right

I asked the frontend to report a struct key that names no field at the
**literal**, from `literalAssignableTo` ("got K but expected field name",
`Assignability.scala:190-192`, placed by `errors(lit, t)(n)`,
`ExprTyping.scala:238`). That rule never runs. The key is an identifier node of
its own: `ParseTreeTranslator.scala:1223` makes it `PIdentifierKey(id)` with
`id` a `PIdnUse`; `NameResolution.scala:373-380` resolves such an id on the
enclosing struct and gives `UnknownEntity` when it is no field; `wellDefID`
then reports "got unknown identifier K" **at the key** (`IdTyping.scala:23`).
The literal is a parent of that child, and `createWellDef` runs no rule on a
node with a child that is not well-defined (`BaseTyping.scala`,
`childrenWellDefined`). So the core's report at the key
(`raw_fe_walk.go:391`) is upstream's, and its skipping of the `lit:struct`
handler is upstream's too.

**The detail the integrator asked about**, where `errors(lit, t)(n)` lands for
an inner literal without a type: at the **outer** literal. An element that is
`{ ... }` with no type before it is `PLitCompositeVal(lit)`, a `PCompositeVal`
(`ParseTreeTranslator.scala:1240`), not a `PCompositeLit`; it matches no rule
of `wellDefActualExpr` (there is none for `PLiteralValue`, `PLitCompositeVal`
or `PCompositeVal`), and the outer literal's property reaches it through
`compositeValAssignableTo` (`Assignability.scala:175`), a `result` with no node
of its own. So a structural error of an inner literal (a bad key order, an
unassignable value, a wrong count) is reported on the line of the outer literal
that carries the type. **The corpus has no case**: a search of every annotated
`type_error` line for a keyed composite literal found none (the audit is in
this commit), so nothing is pinned for it. This lane's `tyStructLit` reports
at the outer literal and agrees.

`features/structs/literals.gobra:21` is `ExpectedOutput(assert_error:...)`, a
failing assertion, and `features/global_consts/global-const-2.gobra:11` is
`cell{42}`, unkeyed: its error is that a struct literal is no constant. Neither
showed my reading. No change requested.

## 3. Frontend: what `direct` means in `elements` is not what the comment says

`elements` gives an unkeyed element the element type as context when `!direct`,
and a keyed element's value the element type only when `direct`
(`raw_fe_walk.go:405-407`). Upstream gives the context from the parent literal
whenever the element is a composite value of a sequence, set, multiset, slice,
ghost slice or array type (`ExprTyping.scala:1021-1073`,
`getTypeFromCtxt`). For an array or slice literal of a **named** type (`T{1, 2}`
with `type T []int`), `direct` is true, so an unkeyed element gets no context,
and `[N]T` with `N` an untyped constant expression still works because the
length is typed before `elements`. This lane has found no pinned file where the
two disagree, but it is a difference in principle. **No change requested**;
recorded so that a disagreement on a named-array literal is traced here first.

## 4. Frontend: the core reports one structural message that is upstream's

Registering `type:struct` (this lane, `raw_ty_struct.go`) makes `structure()`
skip its refusal of an embedded field (`len(f.Names) == 0 && feTypes[
"type:struct"] == nil`) and hand the struct to this lane. This lane then
returns the members with embedded ones included. Two consequences the core
should know:

- `structure()`'s `seen` check ("two fields with one name", a refusal) still
  runs first, on named fields only. Upstream reports a repeated field name at
  the struct as a **type error** (`structMemberSet(..).errors(t)`, "type T has
  member N more than once"), not a refusal. This lane reports it too, so a file
  with a repeated field name is refused before its error is reached. Pinned:
  none of this lane's fixtures has one. **Request:** move that check out of
  `structure()` when a lane has `type:struct`.
- The core keeps "invalid recursive struct" and "a field with a pointer to a
  pointer" (`raw_fe_check.go` `structs`). The second is upstream's
  `isNotPointerTypeP` (`UnderlyingType.scala:182-192`), which the core refuses;
  upstream reports it as a type error at the field (`wellDefStructType`,
  `TypeTyping.scala:116`). A refusal makes the file undecided where upstream
  says type error. No fixture of this lane has one; recorded for the inventory.

## 5. Frontend: `=`, the assignment operators and the bounds of a constant are the frontend's

**Decided by the integrator.** Literals, arithmetic, `&& || !`, unary minus, `=`,
the assignment operators, `++` and `--` belong to the frontend lane, which uses
this lane's `RULES.md` for the integer bounds. This lane registers no key for
any of them. What remains here is the trace of the sites that depend on them,
so that a disagreement is traced to the right rule:

- `features/arrays/array-type-fail2.gobra:9` (`b = a`, `[42]int = [12]int`):
  `feAssignableAll` must fail for `=`. `raw_fe_walk.go` `stmt` types both sides
  of `=` and, at `0bb5884`, runs no assignability check on them (`:879-898`);
  `short` (`:=`) does, through `assignable`. Rule: `StmtTyping.scala:72`,
  `multiAssignableTo.errors(rights map exprType, lefts map exprType, mayInit)(n)`.
- `issues/000249.gobra:18` (`a = b`, `*cell = *pair`): the same.
- `features/arrays/array-literal-fail10.gobra:8`
  (`([3]int{1, 2, 3})[1] = 42`): a left side must be assignable
  (`Assignability.scala:142-156` `assignable`: the element of a literal is not,
  since the literal is not addressable). Reported by `assignable.errors(a)(a)`
  at the left side (`StmtTyping.scala:71`). At `0bb5884` nothing runs it.
- `features/integers/int-bounds1.gobra:8, 14, 19`: `assignableWithinBounds`
  from the literal (`ExprTyping.scala:225`), from both operands of `y -= 32768`
  with the left side's type as context (`S:79-83`), and from `-1` with context
  `uint`. `RULES.md` "Sized integers" has the bounds; `raw_ty_type.go`
  `tyIntBounds` was checked against `TypeBounds.scala` for all 13 kinds.
  This lane runs the same check from a conversion (`call:conversion`,
  `issues/000128-2:9` is the frontend's `int64 + int` merge).

`:|` stays this lane's by the contract, and the core already types it in full
before the registry (`raw_fe_control.go:156-164`: define the variable as ghost
with its type, then type the condition, then `condition`, which is upstream's
`comparableTypes.errors(.., BooleanT)` and `isPureExpr`,
`GhostStmtTyping.scala:45-49`). So no key is registered for it: a handler that
never runs is a false claim. Pinned: `assign-such-that/non-bool`, `redeclare`,
`undeclared-in-rhs`, `ghost-only`.

## 7. Integrator: where a type error and a refusal meet — answered

The rule stands: a refusal outranks type errors, because the list of errors may
be incomplete. It does not affect `issues/000043.gobra`: the refusal at
`raw_fe_check.go:417` applies only to a file that also has functions, and that
file has none, so its six errors should be reported. No change requested; this
lane keeps following the rule.

## 8. A use of a value whose declaration failed — answered, and my reason was wrong

**Answered by the integrator; no general rule.** In upstream a name whose
declaration failed is invalid: `SingleLocalVariable` gives an unsafe message
when its value is not well-defined (`IdTyping.scala:72-74`), and
`omitMessagesForUseLikeId` turns that into "unsafe without a message" for a use
(`:36`); `createWellDef` then skips every parent of it (`BaseTyping.scala`,
`childrenWellDefined`). So the walk is right to be silent on a parent of such a
value, and `issues/000128-2.gobra:57` needs no rule for `assert`.

A selection is the exception, for its own reason, which I first stated wrong (I
cited `ExprTyping.scala:98`, the `PDot` rule, which never runs on an unsafe
child). The selector `x` of `snd.x` is an identifier node as well: it resolves
to `UnknownEntity` on a type that is not known, and `wellDefID` reports
"got unknown identifier x" **at that name** (`IdTyping.scala:23`). That is the
second error upstream has on lines 57 and 67.

This lane's `sel` handler is reached directly by `selection`, before the skip,
so it is the right and only place. It now reports that message at
`x.Sel.Pos()`, and only when the base is `feInvalid`; a base that is
`feUnknown` is still a refusal (`raw_ty_struct.go`). The core's own
`selection` reports the same message at the same node when no lane has `sel`
(`raw_fe_walk.go:505`). Pinned: `issues/000128-2.gobra`.

## 9. `elements` skips the `lit:` handler on an unknown struct key — withdrawn

This was §2 seen from the dispatcher's side, and it is withdrawn with it: the
report at the key is upstream's (`IdTyping.scala:23`, through
`NameResolution.scala:373-380`), and skipping the literal is what
`childrenWellDefined` does there. `raw_fe_walk.go:383-400` is right as it
stands. No change requested.

## 10. Frontend: a call of a function value is refused before any rule

`raw_fe_walk.go` `call` (the plain-call path, `:576-602`) types the callee and
the arguments, with the callee's parameter types as the context of each, and
then refuses unless `c.callee(x)` names a declared function or method:
"a call of something other than a declared function". It never asks `c.rule`,
so no registered key can type the call. Upstream's rule applies to a callee of
any function type: `exprType(callee) match { case FunctionT(args, _) =>
multiAssignableTo.errors(..) .. }` (`ExprTyping.scala:274-287`), and the type is
the result (`:775-786`). A `func`-typed parameter, variable or struct field
called in the ordinary way is legal Go and types in Gobra.

In the regressions corpus this is a closure call only (`c(10) as f`,
`features/closures/*`), which is the frontend's by the contract, with its
`as` spec-use. This lane has pinned no file with a plain call of a
`func`-typed value, so nothing is blocked on it today. **Request, when a lane
needs it:** have `call` ask `c.rule(sc, "call", kind, x)` before the refusal at
`:599`, as `selection` now does for `sel`. This lane would register `call` and
run `E:274-287` (arguments assignable, `feAssignableAll` with the variadic
rule) and return `fn.Elem`; a declared function or method keeps its own path.
`type:func` (the type expression) is this lane's and written (`raw_ty_type.go`).

## 11. Abstraction: `acc(P(x))` reaches this lane's fallback and is refused

The contract gives `acc(e)` for memory to this lane and a predicate access to
abstraction. At `6ef123d` abstraction registers `form:acc:assertion` only; no
lane registers `form:acc:pred`. The dispatcher's kind for `acc(P(x))` is the
kind of `P(x)`, a predicate, which reaches this lane's generic `form:acc`, and
that handler refuses a kind it does not know (never a false type error). So a
file with `acc(P(x))` is undecided until abstraction registers its key, which
it may do without a collision: nothing of this lane's is shared with it, by
script. Upstream rewrites such an access to `PPredicateAccess`
(`ParseTreeTranslator.scala:2340`), so the two never meet.


## 12. Heap: the form of a struct value, and places in memory

Written in `raw_ty_lower_value.go` and `raw_ty_lower.go`. A struct value is
`tyStruct{t, parts}`: one executor value for each of `feUnder(t).Fields`, in that order,
ghost and embedded ones too; a field that is a struct is a `tyStruct` again. An array
value is `tyArray{t, cols}`, one sequence for each scalar of the element type.

Two functions go between a value and the terms of its scalars, in the order in which
`heapLeaves` lists the cells of a struct (fields in order, nested ones in place):

- `tyFlat(r, v) ([]*logic.Term, bool)`: value to terms, for a store of a whole struct,
  `*p = v`, `x = v` and `p.in = v`;
- `tyBuilt(r, t, terms) (any, rest)`: terms to value, for a read of a whole struct, `*p`
  or `x` for `x@`. Ask `tyLeaves(t)` first: it is false for a type with a part that is not
  one term. An array in a struct is one leaf here for each scalar of its element, not one
  for each cell, so refuse a struct with an array until arrays in memory exist.

`sel:struct`, `index:array` and their `assign:` keys ask `c.shared(place)` first and hand a
place in memory to what is registered for `mem:sel`, `mem:index`, `assign:mem:sel` and
`assign:mem:index`, which are your `heapReadValue` and `heapStoreStmt`. A field behind an
embedded pointer is refused.

`term(r)` of a struct is a constructor term of a sort of its own, for arguments of
functions and predicates. It is never the value of a cell; its sort is not that of any
cell, so your check of the sorts refuses it.

## 13. Collections: `seq(a)`, `set(a)` and `mset(a)` of an array that is a value

Needed by `array-convert-fail4`, `array-convert-fail5`, `array-convert-simple1` and
`array-literal-simple3`. `tyArray.sequence()` is `ex_array_toSeq` (ArrayEncoding.scala:200-212)
for elements that are integers or Booleans, and nil for others. In `raw_coll_lower.go`,
`collOperand`, before the `r.stop`:

```go
	case tyArray:
		if t := x.sequence(); t != nil {
			return t
		}
```

and in `collConvertTerm`, after `from := ...`:

```go
	if u := feUnder(feSingle(collChecked(r, f.Args[0]))); u != nil && u.Kind == "array" {
		from = collSeq // collOperand gave its sequence
	}
```

An array in memory gives no `tyArray` (heap refuses to read it whole), so it stays yours.
`x elem a` and `x # a` choose by `collKind`, which is "" for an array, so they need the same
line; without it the builder refuses the term and the file stays undecided.

## 14. Solver: facts from `r.always` inside a quantifier

`thClose` turns the constants made in a body into variables or their terms, in `body` and
`typed`. A fact that the body added with `r.always` (the inverse of a field in heap, the
parts of a struct term here) keeps the constant, so inside the quantifier it is missing.
No proof becomes wrong, but a counterexample may be none: with `f` a function of a
`Pair`, `forall i int :: f(Pair{i, 1}) == 0` may be given a model in which `Pair{1, 1}` and
`Pair{2, 1}` are one term. Please either close such facts over the bound variables as well,
or make the query Partial when `r.valid` has one that mentions a constant that `from.isNew`.

## 15. Heap: `==` of pointers to a type of size zero (review T54)

`tySizeZero(t *feType) bool` in `raw_ty_lower_value.go` takes the type that is pointed to. In
`heapPointerEq` and `heapPointerNe`: if it is true and neither term is `HeapNilRef(b).t`, stop the
run. With one side nil the comparison of the references is exact. The operand's type can be
that of either side, except that of a literal `nil`.

## 16. Abstraction: a method with a ghost pointer as receiver is not one of `T`

`absMemberOf` (`raw_abs_interface.go`) takes every receiver that is not `*T` for `T`. Upstream has a
method of `gpointer[T]` in the set of neither `T` nor `*T` (`MemberResolution.scala:264-281`). Hunk, after
`case len(path) != 0`:

```go
	case tyGhostReceiver(n):
		return nil
```

Until then `tyResolve` refuses a file in which a type that is used as an interface has such a
method under a name that the interface asks for. The refusal can go with the hunk.

## 17. Heap: ghost pointers are typed now

`gpointer[T]` is `feType{Kind: "gpointer", Elem: T}`. `new(T)` in ghost code, `&` of a ghost location
and `&T{..}` in ghost code have it; the value of the last three is your `heapPointer`, as before.
Everything that reads or writes through one is refused by heap or has no key:
`fresh gpointer`, `zero gpointer`, `sel:gpointer`, `index:gpointer`, `bin:==:gpointer`, `bin:!=:gpointer`, their
`assign:` keys, `heapLocOf` and `heapBase`. In Gobra's encoding both kinds of pointer are the same
reference (the ghost separation has kept them apart), so the handlers of `pointer` fit.
`tySizeZero` applies to both.

## 18. Abstraction: a promoted method next to one of an embedded interface

`absMemberOf` asks `absEmbeds` only if `c.method` finds nothing. In `struct{ B; I }`, where `B` embeds a
type with a method `M` and `I` has `M` itself, `c.method` gives the deeper one and upstream takes that
of `I`. Hunk, before `case len(path) != 0`:

```go
	case len(path) != 0 && tyFromInside(c, t, name):
		feOutside("a promoted method %s next to one of an embedded interface", name)
```

Until then `tyResolve` refuses such a file if the type is used as an interface with that member.

To resolve these members instead of refusing them, a selection needs the entity, the path of embedded
fields and a lowering that goes through it; `tyChains` gives the path.

## 19. Heap: a string in a cell

A value of type `string` is a `collValue` of the sort `collSort(feString)`, `Opaque("string")`
(`raw_ty_string.go`). For `s@ := "x"`, `*string` and a field of type `string` in memory: that sort in
`heapElemSort`, `collValue{v}` in `heapValueOfSort`, and in `heapZeroOf` the term of `tyString(r, "")`.
Needed by `strings0` (`sharedStrTest`).

`[]byte(s)` is yours too, since it makes memory: a new slice with every cell owned in full, as long as
`s`, with `slice[i]` equal to the byte `i` of `s` (`StringEncoding.scala:94-160`). `tyLengthOf(r, s)` is the length.

## 20. Frontend: integers of every type are numbers, and constants of other types

Two hunks in `raw_fe_lower.go`. The first gives every integer type a value: fresh, zero, literals,
constants, `==`, `<`, arithmetic and conversions, all at once.

```go
// feScalar is "int" or "bool" for a type that the executor knows by itself. Every
// integer type is an unbounded integer in Gobra: IntEncoding.scala has one Viper type for
// all, conversions between them change nothing, and bounds are stated and asked for only
// with --overflow, which the shared loader refuses. A permission and a string are not one.
	case feIsInt(u):        // was: u.Kind == "int" || u.Kind == "untypedint"
		return "int"
```

The second is in `value`, at a name of kind `const`, before `return l.stop(r, e, "this constant", kind), true`:

```go
			if f := feLowerings.Values["constant:"+c.kindOf(t)]; f != nil {
				return f(r, e, s), true
			}
```

This lane has registered `constant:string`, and `literal` for every literal.

## 21. Collections: `sliceToSeq` does not depend on the heap

`collSliceToSeq` is not called yet. When it is: its function has only the array, the offset and the
length as arguments, so `seq(s)` before and after `s[0] = 5` is one term, and `collSeqPosition` then says that its
first item is the old value and that it is 5. From that everything follows. The result also has to
depend on what is stored, as in Viper, where a function depends on the part of the heap in its
requires. `tyToString` makes a new constant for each evaluation and marks it incomplete.

## 22. Heap: making and writing a ghost slice

`ghost []T` is typed now (`raw_ty_ghostslice.go`), as `feType{Kind: "ghostslice", Elem: T}`. Upstream has one encoding
for both kinds of slice (`Desugar.scala:2943, 4001`). You have the keys for reading, length, slicing, fresh and zero.
Three are missing, and your handlers for a slice use only `feUnder(t).Elem`, so by reading they fit as they are:

```go
	// Makes
	"call:make:ghostslice": heapMakeSlice,
	"lit:ghostslice":       heapSliceLit,
	// Stmts
	"assign:index:ghostslice": heapStoreStmt,
```

Until then such a statement is refused.

## 23. Abstraction: a deeper interface does not stop a promoted method (V3)

`tyInsideBefore(c, t, name, path)` in `raw_ty_struct.go` is `tyFromInside` with the path that `c.method` gave. It is
false if the method is strictly shallower than whatever is inside, and then the method counts. In `absMemberOf`:

```go
	case len(path) != 0 && tyInsideBefore(c, t, name, path):
```

`tyFromInside` stays as it is, for the places without a path.
