# Typing rules of this lane

Status: written before the handlers, from the sources. Nothing has been compiled.
`E:` is `upstream/gobra-d2c5af5/src/main/scala/viper/gobra/frontend/info/implementation/typing/ExprTyping.scala`,
`S:` its sibling `StmtTyping.scala`, `T:` `TypeTyping.scala`,
`G:` `ghost/GhostStmtTyping.scala`, and `P:` the property file of the name:
`Assignability.scala`, `Addressability.scala`, `Comparability.scala`,
`Convertibility.scala`, `TypeMerging.scala`, `Orderability.scala`, all under
`.../implementation/property/`.

`PINS.json` holds the fixtures: 25 upstream files, each with its sha256 and every
`ExpectedOutput` annotation with the line it speaks about. Both were read by a
script from the bytes, not written by hand, and the digest of each equals the one
in `inventory/blockers.json`.

## How a handler behaves

The registry (`F/raw_fe_registry.go`) runs a handler for its key. A handler

1. asks `c.typeOf` for every child and returns `feInvalid` without a word if a
   child is `feInvalid`: upstream runs a node's rule only if all its children are
   well-defined (`E:BaseTyping.scala` `childrenWellDefined`, `createWellDef`), so
   the child has reported already;
2. refuses (`c.refuse`, returns `feUnknown`) if a child is `feUnknown`, or if the
   node is a shape this file has no rule for. It never returns a type for what
   it has not checked;
3. reports (`c.report`, returns `feInvalid`) with Gobra's message where upstream
   reports, at the node upstream reports at;
4. returns the type that upstream's `exprType`/`typeSymbType` gives.

The order of checks inside a handler is upstream's order, since the first message
that holds decides the line.

## Keys this lane registers

Read from the registry of `raw_ty_*.go`, which is the source of truth; this list
is regenerated when it changes. A stem is registered once: `index`, `slice`,
`call:len`, `call:cap` and `un:*` decide by the kind of their first operand. The
collections lane's `stem:kind` keys (`call:len:seq`, `index:seq`, `slice:seq`,
`lit:seq`, ...) are looked up first and take a collection operand, so this
lane's generic handler never sees one. No `stem:kind` key of a stem that is
this lane's is registered, except `index:gomap` and `un:*:gpointer`, which are
different handlers.

- **Types** (7): `type:array`, `type:func`, `type:map`, `type:pointer`, `type:slice`, `type:struct`, `type:variadic`
- **Expressions** (20): `bin:<`, `bin:==`, `bin:>`, `call:cap`, `call:conversion`, `call:len`, `call:make`, `call:new`, `index`, `index:gomap`, `index:pointer`, `lit:array`, `lit:gomap`, `lit:slice`, `lit:struct`, `sel`, `slice`, `un:&`, `un:*`, `un:*:gpointer`

Which keys the core still types itself (`literal`, the arithmetic and logical
`bin:`, unary minus, `=`, the assignment operators, `++`/`--`) is the frontend's by
the integrator's decision; this lane registers none of them (REQUESTS.md §5).
`sel` and `type:struct` reach the registry because the frontend's walk asks for
them before its own rule (`raw_fe_walk.go` `selection`, `structure`). `stmt::|`
is typed in full by the core before the registry and is not registered.
## Types

- **`[N]T`** (`T:41-46`, `T:170-173`). `N` must be a constant integer
  (`intConstantEval`); a non-constant one is "expected constant array length, but
  got N" at the type. A negative one is "array length should be positive, but got
  N" at `N`. Zero is allowed. The type is `array{Len: N, Elem: T}`. `T` must be
  a type.
  Fixtures: `array-type-fail1` (−12 at line 8), `array-type-fail5` (`N` = −4 at
  line 10), `array-literal-fail5` (`[n]bool` with `n` a parameter, line 9).
- **`[]T`** (`T:49`, `T:175`): `slice{Elem: T}`. `...T` (`T:48`): `variadic`.
- **`map[K]V`** (`T:57-60`, `T:179`): `K` must be comparable
  (`P:Comparability.scala:42-52`: a struct is comparable iff every member is; a
  slice, map or function type is not) and not a ghost struct with ghost fields,
  else "map key K is not comparable" at the type. Type `gomap{Key, Elem}`.
- **`*T`** (`T:202-205`): `pointer{Elem: T}`.
- **`struct{...}`** (`T:222-237`): `struct{Fields}` in declaration order, an
  embedded field as a field with `Embedded` set. A field may not be a pointer to
  a pointer (`T:108-112`, `isNotPointerTypeP`); a struct may not be cyclic
  through fields or arrays of fields (`T:114-160`, `cyclicStructDef`), which is
  "invalid recursive struct" at the struct, and at the `type` line
  "invalid recursive type T" (`S:44-52`). Ghost embeddings in a non-ghost struct
  are an error (`T:110-112`).
  Fixtures: `issues/000043` (six sites), `structs-simple4`, `000021`, `000028`.
- **Sized integers** (`T:150-163`). `int8 int16 int32 int64 rune uint uint8 byte
  uint16 uint32 uint64 uintptr` are `IntT(kind)`. A constant expression must be
  in the bounds of its type: `P:Assignability.scala:281-295`
  `assignableWithinBounds` gives "constant expression E overflows T" at the
  expression, run from `E:225` on every literal and from `E:513-540` on both
  operands and the result of an arithmetic node, against the merged type. The
  bounds of an unsigned type reject a negative constant (`int-bounds1:19`,
  `u = -1`).
  Fixture: `int-bounds1` (lines 8, 14, 19).

## Expressions

- **Literal of a composite type** (`P:Assignability.scala:178-277`,
  `literalAssignableTo`; reported at the literal, `E:232-237`). The type is the
  written type (`E:1060-1068`); for `[...]T{..}` the length is the number of
  elements. For an **array** of length `len`:
  keys must be constant integers ("expected integers as keys in the literal"),
  distinct ("found overlapping keys"), non-negative ("found negative keys"),
  below `len` ("found out-of-bound keys"); unkeyed elements take their position
  as key. A key that is not a constant counts as its position. Then every value
  must be assignable to the element type. Upstream does **not** check that a
  keyed array literal fills every index, nor that the number of unkeyed elements
  is at most `len` by itself: `[2]int{1, 2, 3}` fails because key 2 is
  out of bound (`keyElementIndices`, `P:347-354`), and `[1]int{1: 42}` likewise.
  Mixed keyed and unkeyed elements: `keyElementIndices` gives `1, 1` for
  `[2]int{1: 10, 20}`, so "found overlapping keys" (`array-literal-fail12`).
  For a **slice**, the same minus the upper bound. For a **struct**: either all
  elements keyed by a field name or none; keyed elements must name a field ("got
  K but expected field name") and be assignable to it; unkeyed elements must be
  as many as there are fields and embedded members, in order, each assignable
  ("number of arguments does not match structure"). An empty literal is always
  fine.
  Fixtures: `array-literal-fail1, -3, -12, -13, -14, -15`, `global-const-2`,
  `000021`.
- **Index `x[i]`** (`E:369-430`, type `E:790-810`). For an array, a pointer to
  an array, a slice, a string or a variadic: `i` must be an integer. For an array
  (or pointer to one) of length `l`, a constant `i` outside `[0, l)` is "index i
  is out of bounds" at `i`. For a string, a constant `i` outside the constant
  string is "I is not a valid index of string S." at the expression. A map takes
  an index assignable to the key type and has the type `(V, bool)`. Any other
  base: "I index is not a proper index of B" at the index. Type: the element;
  for a string, `uint8`; for a map, `single{Elem: V, Args: [V, bool]}`.
- **Slice `x[l:h:c]`** (`E:432-474`, type `E:812-833`, `arraySliceBounds`
  `E:706-732`). Array (addressable, else "array X is not addressable"), pointer
  to array, slice, string (no third index, else "invalid slice with base ..."),
  sequence (collections). Bounds that are constants must be within `[0, len]`
  where `len` is known, else "index L is out of bounds" at the bound; low > high
  and high > cap are "invalid slice indices: low > high" / "high > cap" at the
  expression, only when both are within bounds. Type: `[]Elem` for an array,
  else the base type.
- **`len(x)`, `cap(x)`** (`E:586-608`, types `E:1192-1199`, `E:850`).
  `len`: array, slice, ghost slice, string, variadic, map, pointer to array give
  `int`; sequence, set, multiset, math map, ADT give the untyped integer and
  require purity (collections); anything else is "expected an array, string,
  sequence or slice type, but got T" at the argument. `cap`: array, slice, ghost
  slice, pointer to array give `int`; else "expected an array or slice type, but
  got T".
- **`new(T)`** (`E:609`, `E:863`): `pointer{Elem: T}`; `T` must be a type.
- **`make(T, n...)`** (`E:611-641`): each argument assignable to `int` ("is not
  assignable to") and non-negative if constant ("arguments to make must be
  non-negative"); slice: at most two ("too many arguments to make(T)"), at least
  one ("missing len argument to make(T)"), len <= cap ("len larger than cap in
  make(T)"); map: at most one and a comparable key; channel: at most one
  (abstraction lane); anything else "cannot make type T" at the type. Type: `T`.
- **Conversion `T(x)`** (`E:263-271`, type `E:774`, `P:Convertibility.scala`):
  `x` must be an expression and convertible to `T`
  (`feConvertible`, `raw_fe_types.go`): assignable; any integer to any integer,
  to a float, or to `perm`; `[]byte` and `string` in both directions; identical
  underlying types; two pointers whose elements have identical underlying types
  when not both are named. Else "X is not convertible to T" at the call. An
  integer conversion's argument must be within the bounds of `T`
  (`intExprWithinTypeBounds`, `E:734-746`).
  Fixture: `issues/000128-2` (lines 9, 37, 46, 54, 57, 64, 67).
- **Call `f(a...)`** (`E:274-323`, type `E:775-786`). `f` must have a function
  type, else "type error: got T but expected function type" at `f`. The
  arguments must be assignable to the parameters, with the last parameter
  variadic (`feAssignableAll`, `raw_fe_types.go`, from
  `P:Assignability.scala:51-102`); "cannot assign N to M elements" at the call
  when the counts do not match. Type: the result.
- **`&x`** (`E:476`, `E:834-836`): `x` must be effectively addressable
  (`P:Addressability.scala:20-52`): a variable, a dereference, a slice element,
  an array element of an addressable array, a field of an addressable struct, a
  composite literal. Type `pointer{Elem: type of x}`.
- **`*p`** (`E:47-55`, `E:105-112`): `p` must be a pointer, else "expected
  pointer type but got T" at `p`. Type: the element.
- **`x.f` on a struct or a pointer to one** (`E:57-98`, member lookup,
  `structMemberSet`): a field of the struct or, through an embedding chain, of
  an embedded struct at depth 1 then 2, and so on, shallowest first; a name at
  two places of the shallowest depth is ambiguous. Type: the field's type.
- **Comparison** (`E:485-506`, type `E:844-846`). `== != < <= > >=`: one
  operand assignable to the other's type, else "neither operand is assignable to
  the type of the other operand" at the operator; then for `== !=` both
  comparable (`feComparable`), "L is not comparable with R" at the operator; for
  the orderings both ordered (`P:Orderability.scala`: integer, perm, float,
  string). Type `bool`.
  Fixtures: `array-type-fail3` (`[1]int == [2]int`, line 7),
  `array-literal-fail8` (line 8).
- **Assignment `l = r`, `l op= r`** (`S:67-83`). Each left side assignable
  (`P:Assignability.scala:142-156`: a variable, an index of an array, slice,
  variadic or map, a dereference, `_`; a constant or a call result is not), the
  right sides assignable to the left types (`feAssignableAll`), "cannot assign N
  to M elements" at the statement; for `op=`, `l`'s type compatible with the
  operator (`compatibleWithAssOp`: integer, or string with `+`), else "type
  error: got T, but expected type compatible with OP" at the statement.
  Fixture: `array-type-fail2` (`[42]int = [12]int`, line 9), `000133-2`
  (`IntType = int`, line 11), `int-bounds1` (`y -= 32768`, line 14).
- **Short declaration `l := r`** (`S:85-93`): right sides assignable to the
  types the names get; a name already declared in the same scope is "got
  duplicate identifier X" at the name (the frontend's `define`).
- **`var x T :| P`** (`G:45-49`): `P` must be an expression ("expected
  expression, but got P"), comparable with `bool` ("P is not comparable with
  bool") and pure ("expected a pure expression without permissions"); all at
  `P`. The variable is ghost. `x` is defined before `P` is checked, so `P` may
  mention `x` but nothing else new.
  Fixtures: `non-bool` (line 8), `redeclare` (line 12), `undeclared-in-rhs`
  (line 10). `ghost-only` needs ghost separation, the frontend's.

## What differs from Go, and is followed

- A struct conversion needs identical underlying types, so field order matters
  (`000128-2`), as in Go.
- Upstream's assignability is between types, not values, so an untyped constant
  is accepted where a typed one is not (`E:411-415`, map index).
- A non-constant array length is a type error in Gobra (Go allows `n` only for
  a constant `n` too, so this agrees).
- `len` of a map is allowed; `cap` of a pointer to array is allowed.

## Not modelled here, so refused

Interfaces, channels, type assertions, `range`, `append`, `copy`, `delete`,
`iota`, `float`, closures, method calls and method expressions, ghost pointers,
`new` in ghost code, `make` of a channel, a conversion of a type with an
interface. Each refuses with its position; the file stays undecided.
