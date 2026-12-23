# Review of the typing rules

By lane/review-typing. Everything here is read from source: nothing was compiled or
run, and no verdict of upstream was measured. `F/` is `internal/nativegobra/front/`,
`I/` is `upstream/gobra-d2c5af5/src/main/scala/viper/gobra/frontend/info/implementation/`,
`R/` is `upstream/gobra-d2c5af5/src/test/resources/regressions/`.

Written so far: literals, arithmetic, constants, Go's own types, collections, predicates,
interfaces and channels. **Not finished**, see "Not read".

## What was read, at which commit

| Lane | Commit | Read |
|---|---|---|
| frontend | `717a940` (contains `19f877c`) | `raw_fe_arith.go`, `raw_fe_constant.go`, `raw_fe_types.go`, `raw_fe_registry.go`, `raw_fe_walk.go`; most of `raw_fe_check.go`; the fixes for F27 to F30 |
| types | `ac97bc7` | `raw_ty_type.go`, `raw_ty_expr.go`, `raw_ty_lit.go` (all three unchanged since `25a8ee9`, by `git diff`), `raw_ty_struct.go` |
| collections | `7565b8d` | `raw_coll_types.go`, `raw_coll_typing.go`, complete |
| abstraction | `1d663c5` | `raw_abs_typing.go`, `raw_abs_interface.go`, `raw_abs_channel.go`, complete |

The fixes were read later, at the commits named in "Second reading of the fixes".

### Not read

- The other `raw_abs_*` files: closures, state, fold, proofs.
- `raw_fe_stmt.go`, `raw_fe_control.go`, `raw_fe_parse.go`, `raw_th_*`, `raw_flow_*`, and
  `raw_fe_ghost.go` beyond `separate`, `plainNames` and `holds`.
- Upstream: `MiscTyping`, and the parts for closures and `match`.

## May it be merged, from the typing side

State of types `9798456`, frontend `faea06e`, collections `23f502f`, abstraction `1d663c5`.

- **lane/types at `9798456`, with `raw_ty_acc.go`: yes**, as code that decides nothing yet. No crash or compile error found by reading,
  and no typing key or top-level name twice when these files join phase2 `d937f26`. Before a verdict counts: T40 for methods, T18, T12, T46.
- **lane/frontend, the files read: yes.** T30 and T36 are closed. Before a `parser_error` counts: T47 and T48.
- **lane/collections, the two files: yes.** Before a verdict counts: T44, a type error on correct programs. It is in phase2 already (`bcf7d5c`).
- **lane/abstraction, the three files: yes.** The lane reports T29 fixed in `bee523e`; that fix has not been read here in full.

## Second reading of the fixes

This section holds where it differs from the findings below. Read: types `6ef123d`, frontend `c108717`
(typing in `efdcc0e`; `f1008da` adds only a refusal), collections `c3db1fd`.

**Closed.** types: T1, T2, T5, T13, T20. frontend: T3, T7, T8, T11, T14 to T17 (T8, T14 and parts of T16 by refusal).
collections: T21 except string keys, T23 for Go maps, T24, T26, T28.

**lane/types must not be merged at `6ef123d`.** New:
- **T37. Blocker: `a[0]` on an array crashes.** `tyArrayLen` (`raw_ty_expr.go:76-85`) gives nil for an array itself, only a
  pointer still has a length. `tyIndex` (`:115-117`) then runs `v.Cmp(nil)`. In `tySlice` the length is nil too, so
  `a[0:9]` of a `[3]int` has no error.
- **T38. High, coverage: `&` is refused in every contract and assertion.** `tyAddress` refuses if `c.within[x]`, and contracts are
  ghost code. A text search finds 147 upstream files with an `&` there, such as `acc(&x.f)`. Upstream asks only whether the *location* is ghost
  (`ExprTyping.scala:834-836`). `feSeparation.location` (`raw_fe_ghost.go:351`) answers that. For `new` the test is right.
- **T39. High (b): map keys in function bodies and signatures are not checked.** `tyResolve` runs once, before functions are typed.
  `R/features/maps/maps-fail1.gobra:15` and `maps-fail3.gobra:17` lose their error. The other annotated lines on map keys keep one, from
  `make` (`maps-fail1:17`) and from ghost separation (`maps-fail3:22,27`). Run it from `Bodies` as well, or check in the
  handler when the key is known.
- **T40. Medium (a): false duplicates.** `tyTwiceWalk` counts at all depths. `union` keeps only the shallower member of each embedded
  type, so a hidden one never counts. `S{A; B}`, `A{C; x}`, `B{D}`, `C{x}`, `D{x}` is legal Go and accepted upstream: `C.x` is
  hidden by `A.x`, so only `D.x` is left at depth 2. Here both count and `x` is reported. (An earlier version of this entry embedded one
  type `C` in both `A` and `B`. That is a duplicate upstream as well, of the name `C`.)

Still open there: T4 only through T37; T10 also reports at the selection, where upstream finds a member; T12 for pointers to a named array,
bounds of a named type, `len(m[k])` and `[]uint8(..)`; T18, T19, T22; embedded interfaces (T29).

**collections at `c3db1fd`**: T25 is **not** fixed. `feSingle` does not reduce a name; it needs `feUnder(feSingle(idx))` in both index
handlers, and the same for a sequence key of a named type (T27). String keys (T21) and the rest of T27 are open. New:
- **T41. (a, b) Medium.** `x elem d` for a *dictionary* now compares with the key. Upstream takes the first case, `t.elem`, the value type
  (`GhostExprTyping.scala:169`); only a Go map uses the key.
- **T42. Low.** `x # o` with an option returns `feInvalid` without a report.
- **T43. High, coverage, once merged with `efdcc0e`.** The new check of nested literals calls the `lit:` rules with a literal whose `Type` is
  nil. `collLit` and `collDictLit` refuse that, so `seq[seq[int]]{{1}}` refuses the file (`seq-literal-simple2`, `set-literal-fail8`,
  `multiset-literal-fail13`). Use `c.typeOf(l)`, as lane/types does.

## Third reading

This section holds where it differs from the two before it. Read: types `9798456`, collections `23f502f`, frontend `faea06e`.

**Closed.** types: T4, T37, T38, T39. collections: T21, T25, T41, T42, T43, and T27 except as below. frontend: T30, T36.

**T40 is closed for fields and open for methods. (a) Medium.** `tyTwice` returns as the methods of an embedded type only what *it* embeds.
Its own methods are added one level up, by `methods.init(promoted)`, after the deeper sets have been united. So a method that
hides a deeper one comes too late:

    type S struct { A; B }
    type A struct { C }     func (A) m() {}
    type B struct { D }
    type C struct{}         func (C) m() {}
    type D struct{}         func (D) m() {}

Legal Go. Upstream unites `A`'s methods with those promoted into `A` before it promotes them (`MemberResolution.scala:251`,
`cont(et) union go(..)(et)`), so `C.m` is gone and `m` has one member of depth 2. Native reports `m` twice. A model of both algorithms gives
the same. Fix: for each embedded field, unite the methods of its named type at rank 0 with `pm`, then unite the result into `promotedM`
at 1, and drop `methods.init(promoted)`.

**T44. (a) High. `set(x)`, `mset(x)` and `dict(x)` reject a named type.** collections, `collConversion`. The fix for T27 took the name away
from all four conversions. Only `seq(x)` looks at the type itself (`GhostExprTyping.scala:207`); the other three use `underlyingType`
(`:226`, `:230`, `:242`). With `type T seq[int]` and `x T`, `set(x)` is an error only here. My T27 named only `seq(a)` and `get(o)`. Fix: `feUnder(arg)` for `set` and
`mset`, `feUnder(feSingle(arg))` for `dict`.

**T45. (b) Low.** types, `raw_ty_acc.go`, `tyAccessKind`: a ghost slice is accepted in `acc`. Upstream has `SliceT` only
(`GhostExprTyping.scala:103`), and `GhostSliceT` is another type. The rest of the `acc` rule agrees.

**T46. (a) Low.** types, since T39. A bad map key is now reported after the functions, but the variable keeps its map type. Upstream
gives such a variable no type and is silent about its uses (`IdTyping.scala:72-74`). After `var m map[map[int]int]string`, the line `m[0] = "a"` has an error only here.

Also still open there: T10 at the selection, T12, T18, T19, T22.

### Syntax errors

Asked: is there text that upstream's grammar accepts and native rejects with an error? Read: the lexer, `raw_fe_parse.go`, `raw_fe_stmt.go`,
`raw_fe_expr.go` at `faea06e`, against `GobraLexer.g4`, `GoLexer.g4`, `GobraParser.g4`, `GoParser.g4`, `Parser.scala` and `ParseTreeTranslator.scala`. The keyword tables are equal,
also in which keywords end a line.

`reject` is called in about a dozen places, and each was compared with the rules that can stand there. **Three can be reached by text that upstream reads.** All
are contrived, and no upstream file has them:

- **T47. (a) Low.** `func()(f())`, a conversion to a function type. The parser takes the second parentheses for results, reads `f` as a name, and rejects at `)`:
  "expected a type". The grammar has the conversion (`GoParser.g4`, `conversion`). Go itself reads results here. Refuse inside the results of a function type in an expression.
- **T48. (a) Low.** The receiver of a method in an implementation proof, `(x int) m()`. `late` applies the rule of `visitReceiver`, but upstream uses
  `visitNonLocalReceiver`, which takes any type name. Upstream may report a `type_error` instead. Set `late` only for functions and predicates.
- **T49. (a) Low.** `{ const x }` on one line. `constants` does not stop at `}`, so `typ` rejects. The grammar allows a constant without a value.

**T50. (c) Low.** `numbers` runs over the whole file before the parser. In a file with two syntax errors it reports a number on a later line, not the first error.

**What native cannot read but does not reject.** All of this ends in a refusal, as it should, and must stay out of `reject`:

- `T{..}` with a plain name in the head of `if`, `for`, `switch`, `match` or `package`, as in `if p == T{1} {`. Go forbids it. Upstream reads it: `Parser.scala:717`
  parses again in full LL mode for exactly this. `doubt` covers it.
- `critical f(x) (..)`, where `doubt` covers it too.
- `reveal f(x).y` and `reveal f(x)[i]`. **Worth reading properly**, as real specifications can have it.
- A statement that starts with the contract of a function literal; a function literal with a contract or a name, but no body.
- `for range (x) with i {`; an empty assertion before `;`; `x + = 1`, which is two tokens upstream.
- In the lexer: a line break in a string in double quotes; `"\'"` and `'\"'`; `0x1..3`, where Go's scanner wants an exponent; a lone carriage return.

**The other way round.** Not asked and not complete: the parser reads some text that upstream rejects, such as `invariant` after `decreases`, `x.(type)` outside a
`switch`, several `;` in a row, and `fallthrough`. The checker then has to refuse it, or a file with a `parser_error` could get another verdict.

Whether the reported *line* is upstream's was compared only for the shape of the 25 annotated files, not traced.

## Fourth reading

This section holds where it differs from those before it.

### Part 1: the parser, frontend `95c904b`

Read: the whole change to `raw_fe_parse.go`, `raw_fe_lex.go` and `raw_fe_expr.go` since `faea06e`; `raw_fe_stmt.go` did not change. Not read: `flowLoad`
in `raw_flow_imports.go`, which now loads every package and collects the syntax errors of several files.

| Finding | State |
|---|---|
| T47, `func()(f())` | closed as written: `closure` sets `doubt` while it reads the signature, so the file is refused. Another way in is open, T51 |
| T48, `(x int) m()` in a proof | closed: `late` is put back after the receiver of a proof method, and one from an earlier member is kept |
| T49, `{ const x }` | closed: `constants` stops at `}` |
| T50, the first of two errors | closed. The error at a number is held back and used only if the parser stops at or after it, or not at all. Upstream keeps the first error of its first pass too (`Parser.scala:704-710`) |

`reveal f(x).y`, `reveal f(x)[i]` and slices of them are now read. The call that is revealed is the only one in the chain. With a second call, as in
`reveal f(x).g(y).z`, the file is refused, and `reveal f(x).g(y)` reveals the last call, as the greedy rule upstream does.

**Does the change reject a file that upstream accepts? None of the upstream files, as far as a text search can tell:** no number is followed by a name or
number outside the annotated files, and no file has the forms of T47, T48, T49 or T51. The change itself adds no new `reject`. In general there is one case left:

- **T51. (a) Low. T47 through another type.** `[]func()(f())`, `map[int]func()(f())` and `chan func()(f())` in an expression. `operand` goes to
  `typ`, whose `func` case reads the signature without `doubt`, takes `(f())` for results and rejects at `)`. The grammar has the conversion (`GoParser.g4`,
  `conversion`, `nonNamedType`). Go itself reads results there. Fix: set `doubt` in the `func` case of `typ` as in `closure`, or around the call of `p.typ()` at the end of `operand`.

**Part 1: CLEARED at `95c904b`** (T47 to T50 closed as reported; T51 is low, contrived and in no upstream file).

### Part 2: types `ce19e3c`, and the values in `raw_ty_lower_value.go` at `3db095f`

| Finding | State |
|---|---|
| T40, methods | closed. `tyTwice` unites a type's own methods with what is promoted into it before it promotes them. A model of it and of `MemberResolution.scala:241-260` gives the same duplicates on 20000 random shapes |
| T18 | closed for keys that are no constants and for named constants. It opened T53 |
| T19 | closed: `==` at the start of the left operand, `<` at each operand that has no order |
| T22 | closed for map keys. The other half is open and is the frontend's: `feComparableType` (`raw_fe_types.go:446`) still takes a struct with an embedded `*B` as comparable if `B` has a slice, so `s == t` has an error only upstream |
| T45 | closed: a ghost slice is reported, a ghost pointer is typed |
| T46 | closed: in signatures and bodies a map with a bad key has no type, and what uses it is silent |

No typing key and no top-level name is defined twice when these files join phase2 `05c2f3a`.

- **T52. (b) Low.** `tyTwice` counts methods only. Upstream's set also has the predicates of a type (`receiverSet`, `MemberResolution.scala:199-200`) and the members of an
  embedded interface (`:266`). `S{A; B}` with a predicate `P` on both, or `S{I; J}` with one method in both interfaces, is an error only upstream.
- **T53. (b) Low, new with T18.** `raw_ty_lit.go`, `tyConstKey`. `true` and `false` are plain names for this parser (`raw_fe_expr.go:202`) but literals upstream, so
  `map[bool]int{true: 1, true: 2}` no longer has an error. Except these two names. No upstream file has it.

Open from before, not part of this change: T10 at the selection, T12.

**Zero, fresh and equality, against `StructEncoding.scala`, `ArrayEncoding.scala` and `TypeEncoding.scala`:**

| Case | Result |
|---|---|
| ghost fields | agree. Zero and fresh have them (`StructEncoding.scala:205-207`). `==` leaves them out, except in a ghost struct, and `===` compares them (`:138-175`) |
| ghost fields inside an array | agree. `ArrayEncoding` has no `goEqual`, so elements are compared as by `===` (`TypeEncoding.scala:231`), also for `==`. Go ignores ghost fields there; native follows Gobra |
| a ghost struct inside an actual one, and the reverse | agree: decided anew at each struct, and `===` holds for everything below it |
| embedded fields | agree: one more field, in order. An embedded pointer has the zero value nil |
| blank fields | two of them are a type error on both sides. With one, a comparison that reaches it is refused, as Go skips it and Gobra does not. Zero and fresh have it |
| fields that cannot be compared | `==` never gets here, it has a type error. `===` on a struct with a slice, map, function or interface is refused |
| arrays of length 0, and of structs without fields | agree: equal, with an empty sequence or none. The length comes from the type |

- **T54. (d) Medium. Pointers to a type of size zero.** `tyEqual`, the case `heapPointer`, and the columns of an array of pointers. Go leaves open whether two such pointers are equal. Upstream therefore gives `p == q` an
  unknown value unless one is nil (`TypeEncoding.scala:198-213`). Native compares the references. With `type E struct{}` and `type S struct{ p *E }`, `y := x; assert x == y` is
  proved here and not upstream, and if two references are known to differ, native proves `!=`, which Go does not promise. Size zero is a struct whose fields all have it, or an array of length 0 or of
  such elements (`TypeHead.scala:198-205`). Fix: refuse the comparison for such a pointee, as `INTEGRATION.md` section 3 already does for the memory. **`heapPointerEq` and `heapPointerNe` in `raw_heap_lower.go` have the same
  gap** in phase2 and on lane/heap: for the heap and proof review lanes.

Not judged: whether the terms are sound for the solver (`tyPacked`, `tyShape`), which is the proof side.

**Part 2: typing CLEARED at `ce19e3c`; `raw_ty_lower_value.go` BLOCKED by T54 at `3db095f`.**

### Part 3: T44 in phase2 `75139b4`

**Confirmed.** `set(x)`, `mset(x)` and `dict(x)` reduce a named type with `feUnder`, as upstream does (`GhostExprTyping.scala:226`, `:230`, `:242`), and
`seq(x)` still looks at the type itself (`:207`). The element type of the result is that of the reduced type, as at `:364-387`.

- **T55. (a) Low, new with this fix.** `dict(m[k])` with `map[int]map[int]int` is a type error again. `feUnder` leaves the `single` of a map element in place if the type in it has no name, and upstream looks through it, for
  `dict` only (`:243`, `Single(_: MapT)`). It was right at `23f502f`. Fix: `feUnder(feSingle(arg))` for `dict`; `set` and `mset` are right as they are. The one upstream file with `dict(..)` has a plain name in it.
- **T56. (a) Low. A correction of mine:** the third reading closed T21 completely, but its point about named constants is open. `collConstKey` evaluates a key that is a plain name, and upstream does not
  (`Assignability.scala:332-335`), so `dict[int]int{A: 1, B: 2}` with equal constants is an error only here. Fix as in `tyConstKey`, with the exception of T53.

**Part 3: T44 CLEARED at `75139b4`** (T55 and T56 are low and in no upstream file).

## Fifth reading

This section holds where it differs from those before it.

### Part 1: types `ce19e3c..112cd4d`, typing files

Only `raw_ty_expr.go` and `raw_ty_struct.go` changed.

- **T10: closed.** Of two members of one depth the later one is selected, for fields and methods. That is what `union` keeps when the ranks are equal
  (`AdvancedMemberSet.scala:32`), and the order of the chains is the order of the embeddings. The duplicate is reported at the struct only.
- **T12: closed** for its rows in this lane. A pointer to a *named* array has no index, slice, `len` or `cap`; a bound of a slice is an integer type itself, no named one and no element of a map; `len`, `cap` and `x[i:j]` do not look into
  `m[k]` unless the element type has a name; `x[i]` still does, as `ExprTyping.scala:375`. The row on `[]uint8("abc")` is the frontend's (`feConvertible`) and was not looked at again.

These rules make more programs an error, so the upstream files were searched for each: `len`, `cap` or a slice of a map element, a use of a pointer to a named array, a named integer as a
bound. **None occurs**, so no upstream file gets a false error from the change, as far as a text search can tell.

- **T57. (a, b) Low.** `tyLookup` takes the *first* of two members that the struct itself has under one name. Upstream keeps the later one there too (`init`, `nmp.toMap`, `AdvancedMemberSet.scala:112`; for a field and an embedded type, the embedded one,
  `MemberResolution.scala:56`). `struct{ a int; a bool }` has its error on both sides; only a second error in a use of `x.a` can differ.
- **T58. (a) Low today, high once ghost pointers are typed.** Not part of this change, in phase2 since `9798456`. `tyIndex` reports `p[i]` for `p gpointer[[4]int]`, as `tyArrayLen` knows the actual pointer only. Upstream takes both for an index
  (`PointerT(ArrayT)`, `ExprTyping.scala:380`), and the actual one only for a slice, `len` and `cap`. Nobody registers `type:gpointer`, so such a file is refused before.
  When somebody does, `R/features/ghost_pointer/ghost-array-simple01.gobra:33` gets a false error.

**Part 1: CLEARED at `112cd4d`** (typing files).

### Between the parts: types `112cd4d..9aaacab`

Read: the changes to `raw_ty_struct.go`, `raw_ty_lit.go` and `raw_ty_lower_value.go`, the last one also against `3db095f`, where it was blocked. **Not read: `raw_ty_lower.go`**, the handlers that use these values.

- **T54: closed in this file, the block is lifted.** `==` of two pointers to a type of size zero is refused unless one side is the `nil` constant itself; then it is equality of terms, which is upstream's first branch
  (`TypeEncoding.scala:198-213`). Terms are interned (`solver/logic/term.go`, `mk`), so comparing with the nil term by address is right, and a miss would only refuse. Pointers inside structs come through the same case; an array with such a
  pointer anywhere inside is refused, one of length 0 is not. `tySizeZero` agrees with `TypeHead.scala:198-205`: a named type is looked through, a pointer ends the walk and has a size. A type that
  is missing or was not checked counts as size zero, so it leads to a refusal and never to a proof.
- **T53: closed.** `true` and `false` count as keys again, a declared name does not, also one called `true`.
- **T52: closed, and both sources are filled in time.** `preds` is filled by `absResolve`, which runs at the end of `collect`. `tyTwice` runs from `Bodies`, after all functions. `all()` computes itself from the declared types, which are known by then.
  **No false duplicate found:** an interface counts once, as `cont(s)` does; one behind a pointer counts nothing, as `MemberResolution.scala:254`; what it has twice inside stays a duplicate, as `union` keeps it; a recursive interface
  gives nothing here and has its own error. No upstream file has a struct with two embedded types, so none can be hit. Predicates of a type from another package are not seen, which only misses errors.

- **T59. (b) Medium. A recursive type that the core does not find, and then no walk over types ends.** frontend, `cyclic` in `raw_fe_check.go`. It follows a name only if its declaration is a struct literally. For `type S struct{ x T }; type T S`
  upstream reports "invalid recursive struct", as it reduces `T` first (`TypeTyping.scala:249-251`, `:269`). Native reports nothing, and `tySizeZero`, `tyUnlike`, `tyZeroOf`, `tyLeaves` and `feComparableType` then never return. In Go that is a stack
  overflow, which no `recover` catches: the program ends without a report. `struct{ a [2][2]S }` and `T [2]S` do the same; upstream does not find those two either. Go rejects all three, so no correct file is
  affected, and the crash is older than this change. Fix: follow names in `cyclic` until a struct or array is reached, through any number of arrays, and refuse where upstream finds nothing.

**CLEARED at `9aaacab`: the typing files, and the typing side of `raw_ty_lower_value.go`.** T59 is the frontend's.

### Part 2: predicates, interfaces, implementation proofs and closures, native-parity-next `59f4bb9`

Read: `raw_abs_closure.go` whole; `raw_abs_typing.go` and `raw_abs_interface.go` whole at `1d663c5` and their changes since; and what they rest on in the walk, the ghost separation and the imports. Against `StmtTyping.scala:379-606`,
`GhostMiscTyping.scala`, `ExprTyping.scala`, `Implements.scala`, `MemberResolution.scala`, `GhostTyping.scala`, `GhostWellDef.scala`. Not read: `raw_abs_value.go` and the lowering.

**Pinned files.** The type errors in `manifest.json` are the lines that upstream annotates, in all 39 files of `abstraction/typing` (compared by script).

| Files | Result, by hand |
|---|---|
| the 12 without a type error in `abstraction/typing` | **no false type error found.** `go-routines1` is refused, for `T.isEven(p)` |
| `defunc-fail1`, `pred-construct-fail1`, `foldability`, `000176`, `000506-2`, `000114-1`, `001063-2`, `opaque-interface-fail1` | agree |
| the 8 of `features/interfaces` in the table further down | agree, as before |
| `closures-fail2-captured`, `issues-001029-1` | agree |
| the other 18 in `abstraction/closures` | undecided. Most have `c(x) as f` in an assignment, a `return` or a pure place, which `exprGhost` (`raw_fe_ghost.go:202`) and `pure` (`raw_fe_control.go`) refuse; the rest has no lowering |

**The refusals hide false type errors.** Each of the next three becomes a false error on a *correct* upstream file as soon as the refusal before it is lifted. Fix them first.

- **T60. (a) High, hidden by the refusal of `as`.** frontend, `ExprStmt` in `raw_fe_walk.go`. `f(5) as spec{cs}` as a statement is reported as not executable, since only `reveal` is looked through. Upstream: a closure call is executable
  (`Executability.scala:22`). Files: `closures-calldesc1.gobra:37`, `closures-termination.gobra:32,34`, `defer-simple-05.gobra:37`, and nine lines of `closures-fail1-precondition.gobra`. Fix: accept a `feForm` `as`.
- **T61. (a) High, hidden by the same.** `raw_abs_closure.go`, `absSameName`. A proof about `S1{10}.f` is let in, but the call in its body is compared by names only, so `S1{10}.f(n)` is not found equal and the body is reported. Upstream compares the trees
  (`StmtTyping.scala:401`, `i.base == closure`). Files: `closures-refine-interface.gobra:31` and `closures-proofs-withtermination.gobra:72`. The same for `return reveal foo(a)`, which `absCallIn` does not look through; upstream does not
  ask for `reveal`. Fix: compare the whole expression, and refuse what cannot be compared.
- **T62. (a) High, hidden by `flowImportable`, which is empty.** `raw_abs_typing.go`, `absConstructor`. `shadowed.Bar{1}` with an imported predicate and no hole is taken for a literal, and `qualifiedType` reports "expected type". Upstream asks the
  imported package (`Parser.scala:574-578`). Files: `features/defunc/import-preds.gobra:10`, `import-preds-shadowed.gobra:27`. And if a local type has a predicate with the name of an imported *struct*, `q.T{..}` is taken for a constructor. Fix: for a qualifier, decide by the kind of the imported member.

**Reachable now, though not in an upstream file:**

- **T63. (a) High.** types, end of `tySelection`. A method or predicate that a struct has from an embedded *interface*, and a predicate from any embedded type, is "got unknown identifier". `type S struct { I }`, `s.M()` is legal Go and accepted
  upstream (`MemberResolution.scala:252-254`, `:266`). `raw_abs_interface.go` already refuses this with `absEmbeds`; the selection does not ask. `issues/001053-1.gobra:20` is such a file, hidden only because its interface is imported. This is what was left of T2 and T29. Fix: refuse if
  `absEmbeds(c, t, name, nil)`.

**Low:**

- **T64. (a)** `absShadowed` takes the key of a struct literal for a name: `proof S{x: 1}.f implements g` with a parameter `x` of `g` is reported. Upstream looks for a name that means something outside (`StmtTyping.scala:419-424`).
- **T65. (b)** The parameters of a function literal are not checked for ghost types unless the literal has a `return` with a value: `func f(x seq[int]) {}` in actual code is an error only upstream (`GhostWellDef.scala:206`).

**Agrees**: the choice and typing of constructors in one package; captured variables; specifications with and without keys; `implements` for closures; the shape of proofs with a named closure, their termination and ghostness rules and the lines of the errors; method sets of implementing types;
which errors belong to an interface and which to its implementation.

**Part 2: CLEARED at `59f4bb9` as it stands**, since no correct upstream file gets a type error from these files today. **Not cleared for lifting a refusal:** that of `as` is BLOCKED by T60 and T61, that of imported predicates and interfaces by T62 and T63.

### Part 3: collections `23f502f..515190c`

Read: `raw_coll_typing.go`, `raw_coll_lower.go`, the documents and new controls; compared with native-parity-next `d005a36`.

- **Nothing of the T44 fix in native-parity-next is lost.** The lane has it and builds T55 on it. **native-parity-next does not compile without this commit:** `collUnion`, `collIntersection`, `collSetminus` and `collSubset` are declared in
  `raw_coll_lower.go` and in `raw_coll_typing.go`. `515190c` drops the first. With its `raw_coll_*` files no name is declared twice (by script, `const ( .. )` blocks included; my earlier scripts did not look into those).
- **T55: closed.** Only `dict` looks through a map lookup. **T56: closed.** A plain name is no constant key, `true` and `false` are.
- **Types of an array.** Only `seq(a)` is legal, for an array type without a name. `set(a)`, `mset(a)`, `x elem a` and `x # a` are type errors on both sides (`GhostExprTyping.scala:168-181`, `:207-212`, `:226-233`), so the cases in
  `ArrayEncoding.scala:204-226` are never reached. Native reports them at the same place.
- **Lowering of `seq(a)`: agrees with `ArrayEncoding.scala:200-204`** for a value. Length 0 gives the empty sequence, its length is known. Elements other than `int`, `integer` and `bool`, also under a name, are refused, sized integers too; the sorts of both lanes are the same.
- **An array in memory is never read here.** Only a literal, a zero, a fresh value or a part of one is a `tyArray`. A variable with `@` stops in `feLowered.value`, and whatever else a heap read gives is no `collArray` and is refused. Upstream reads it with permission; that stays undecided.
- **T66. (b) Low. An answer to the lane's request 12: yes.** `seq(m[k])` and `get(m[k])` are type errors upstream, as `exprType` is matched without `Single` (`GhostExprTyping.scala:149-152`, `:207`). Native accepts them. No upstream file has one.

**Part 3: CLEARED at `515190c`.**

### Part 4: types `9aaacab..2c23f7b`, ghost pointers

Read: the changes to `raw_ty_type.go`, `raw_ty_expr.go`, `raw_ty_struct.go`, the documents and `raw_ty_ghostpointer_test.go`; and what they rest on in the walk, the ghost separation, the range rule and the heap handlers.

- **T57 and T58: closed.** `x[i]` takes both kinds of pointer to an array, `x[i:j]`, `len` and `cap` the actual one only (`ExprTyping.scala:380`, `:447`, `:591`, `:601`).
- **Which kind of pointer: agrees.** `new(T)` goes by the context (`:863`): a ghost function, a ghost statement, a contract. `&x` goes by the location and not by the context (`:834-836`, `GhostTyping.scala:130-165`): a ghost variable, parameter, result or field, or what is behind a ghost pointer.
  So `&p.f` with `p *T` stays actual in ghost code. `&T{..}` is ghost in ghost code, and in actual code if an element is ghost, as `ghost-field-ghost-type-simple01.gobra:16` has it. The two kinds are never assignable to each other, `nil` is to both.
- **Method sets: agree with `MemberResolution.scala:264-292`.** `gpointer[T]` has the methods of `gpointer[T]` and `T`; `T` and `*T` do not have those of `gpointer[T]`; those are not promoted.
- **The Select hook changes nothing without a ghost pointer:** it answers only if the value or the receiver of the method is one.
- No handler of the heap reads or writes through a ghost pointer; each refuses the kind.

**The 24 pinned files** are upstream's, byte for byte.

| Files | Result, by hand |
|---|---|
| `ghost-array-fail01`, `ghost-fields-fail01`, `ghost-read-fail01`, `ghost-reference-fail01`, `ghost-reference-fail02`, `ghost-write-fail01`, `ghost-write-fail02`, `pointer-creation-fail01` | errors on the annotated lines and on no other |
| `ghost-array-simple01`, `ghost-nil-simple01`, `ghost-reference-simple01`, `ghost-write-simple01`, `pointer-creation-simple01` | no type error, as annotated |
| the other 11 | refused, for the reasons in TRACES.md |

No upstream file outside these 24 names `gpointer`, and no other one makes a pointer in the body of a ghost function (text search).

- **T67. Low, a test and not the typing.** `raw_ty_ghostpointer_test.go` fails for a refused file that is not in `refusable`. The five `simple01` files of the second row and `own/ghostpointers.gobra` are refused by the lowering until the heap lane's `gpointer` is
  there, as TRACES.md says itself. The tests will fail if they run before that.

**Part 4: CLEARED at `2c23f7b`.**

### Part 5: types `2c23f7b..f722503`, T63

Read: the change to `raw_ty_struct.go`, the documents and `raw_ty_embedded_test.go`.

**T63: closed.** A member from an embedded interface, and a predicate from an embedded type, is refused and no longer reported.

- **No correct file found that still gets "got unknown identifier"** from an embedded interface or predicate. A model of upstream's lookup and of `tySelect`, over 60000 random shapes with methods, predicates, fields and interfaces, never gave two different answers: native agrees or refuses.
- **`s.missing` keeps its error.** `tyFromInside` asks for the name. Only an interface that embeds itself says yes to every name, and it has its own error.
- **Depth.** A method of the type itself wins and is not refused. A nearer field is refused: upstream takes the method at any depth, Go the field. A nearer or equally near promoted method is refused. An interface in an interface is seen (`all()`), also through an embedded pointer to a
  struct, `*S`, `gpointer[S]` and `type P *S`. A pointer to an interface gives nothing, as `MemberResolution.scala:254`. Imported interfaces are refused before this, at the import.
- **Asking before the core changes nothing without an embedded interface or an embedded predicate:** `tyFromInside` is then false, and the hook does what it did at `2c23f7b`. The model has no difference there either.

- **T68. (a) Low, older than this change.** The members of an embedded ADT: `type S struct{ Tree }`, `s.isLeaf`. Upstream promotes them (`adtMemberSet`, `MemberResolution.scala:103-107`), and as far as I can follow it accepts the embedding. Native reports an unknown name. Refuse it in the same place.
- **T69. Low, coverage only.** `S{A}`, `A{I}` and a method `M` of `A` itself, with `M` in `I`: `s.M()` is `A.M` in Go, upstream and the core, but is refused, since `tyFromInside` looks past `A`. A wrapper that overrides a method is written like this. Stop below a type that has the method itself.

No upstream file is affected by either. `issues/001053-1.gobra` stays undecided for its import.

**Part 5: CLEARED at `f722503`.**

### Part 6: heap `7c1dd37..8adcb2b`, handlers for ghost pointers and named pointer types

Read: the changes to `raw_heap_cells.go`, `raw_heap_lower.go`, `raw_heap_slice.go`, the handlers behind the new keys whole, the document and the control; and the callers in native-parity-next `978cc88`.

- **No handler assumes the other kind.** `heapLocOf`, `heapBase`, `heapElemSort`, `heapPointerEq` and `heapLenCap` ask `feIsPointer` of the reduced type. Both kinds are one reference, as in upstream, whose desugarer knows one pointer type.
- **`Elem` comes from the reduced type** everywhere, also for `type P *S`. **`tySizeZero`** is asked for both kinds, on both sides of `==` and `!=`; the comparison with the literal `nil` stays exact. `fresh` is any reference, `zero` is nil.
- **No access skips the permission check.** `sel:`, `index:`, `un:*` and the `assign:` keys of a ghost pointer lead to `heapReadValue` and `heapStoreStmt`, the same two functions as before; `(*z)[4] = 1` comes there through `tyMemory`.
- `len`, `cap` and slices of a ghost pointer have a lowering now but a type error before it. Harmless.
- No lowering key and no name is defined twice with these files in native-parity-next, and nothing they call is missing (by script).
- **The five `simple01` files of T67 lacked only `fresh gpointer` and `zero gpointer`** (`KEYS.md`, and by hand). They have no obstacle left that I can see. `own/ghostpointers.gobra` has one:

- **T70. Coverage, medium, because a test fails on it.** frontend, `functionName` in `raw_fe_call.go`. It takes `*T` and `T` apart but not `gpointer[T]`, so a method of `gpointer[A]` is named `pkg.same`, without its type. In `own/ghostpointers.gobra` the two methods `same` of
  `gpointer[A]` and `gpointer[B]` get one name, and the file is refused with "two functions named". A function and such a method of one name collide too. Always a refusal, never a wrong verdict. `TestGhostPointerControls` fails until this is fixed. Fix: look through a `feForm` with `Op` `gpointer` as through a `StarExpr`.
- **T71. Coverage, low.** `heapLeavesOf`, `raw_heap_cells.go:301`: `heapLocOf` now looks through a value that could be two, such as `x.(*S)`, but the next step takes `feUnder(..).Elem` without `feSingle` and gets `*S` for `S`. `acc(x.(*S))` is refused as "not one cell". It was refused before too. Fix: `feUnder(feSingle(..))`.

**Part 6: CLEARED at `8adcb2b`.**

### Part 7: abstraction `69c7cb6..ec554df`, T61, T62 and T64

Read: the changes to `raw_abs_closure.go` and `raw_abs_typing.go`, and their callers; against `StmtTyping.scala:379-581`, `NameResolution.scala` (`tryLookupAt`) and `Parser.scala:566-602`.

- **T61: closed. No two different expressions are found equal.** `absSameTree` says "same" only for names with one text, literals with one kind and one text, and the five listed forms with equal parts. Upstream compares the trees, too (`i.base == closure`, `:401`), without parentheses and positions.
  - Every other form gives `known` false at any depth: calls, conversions, indices, binary operators, types that are no name. A closure with one is refused before the body is looked at, and a call with one leads to a refusal unless the shape is right without it. "Same" is never given together with "not known".
  - Two ways to write one number or string are left open, so refused: upstream keeps the base of an integer (`Ast.scala:423`). `-1` against `0-1`, one tree upstream, is refused as well.
  - **Names cannot change their meaning between the two places.** The proof brings in only the arguments and results of `f`, which `absHidden` looks for, and the shape of the body allows no declaration. Generic names do not exist in Gobra; a qualified name is compared by both parts.
- **`reveal`: only around the call itself.** The parser gives `reveal f(x).y` a tree with the `reveal` below the selection, which is no call here. `reveal c(a) as f` and `reveal (c(a) as f)` are refused by the parser.
- **T62: closed.** For an import the kind of the member in that package decides, before local names, as `Parser.scala:573-578`. If a package has a predicate and a type of one name, it has a duplicate, is broken, and the error is at the import, once. A package that was refused has refused the file before. A predicate leads to a refusal today, not to an error.
- **T64: closed.** A name counts only if it means something outside. The key of a struct literal counts too if a variable or member outside has its name. That is upstream's rule: `shadowedInside` visits every identifier, keys, fields and methods included (`:419-429`).
- **The files named in the findings get no type error any more:** `closures-refine-interface.gobra:31`, `closures-proofs-withtermination.gobra:72`, `import-preds.gobra:10`, `import-preds-shadowed.gobra:23,27`. The first two are refused later, as proofs that call a method, the other two for the imported predicate.

- **T72. (a) Low.** `absHidden` asks `c.lookup`, which also finds members of a package imported with a dot. `tryLookupAt` looks in the package's own table only. `proof F implements g` with `F` from a dot import and an argument `F` of `g` is reported here only. No upstream file has it. Refuse in that case.

**Part 7: CLEARED at `ec554df`.**

### Part 8: types `8901de2..bb43e35` (head `cf17a00`: its `raw_ty_*` code is the same), strings, P19, ghost `[]T`

Read: `raw_ty_string.go`, `raw_ty_ghostslice.go`, the changes to `raw_ty_lower.go` and `raw_ty_lower_value.go`, the controls, and every
place in `F/` that names the kind `ghostslice`; against `StringEncoding.scala`, `GoString.scala`, `Assignability.scala`, `Convertibility.scala`,
`TypeIdentity.scala`, `StmtTyping.scala:131-138`, `GhostTyping.scala`, `GhostWellDef.scala` and `BuiltInMemberTyping.scala`.
The proof side is review-2's; what is said of it here is only what this reading met on the way.

- **Strings: no false type error and no missed one found.** The commits add no typing rule. `raw_ty_string.go` states what `StringEncoding.scala` states:
  - bytes and not runes (`GoString.length`); escapes as `fromInterpretedLiteral` has them, and `\r` left out of raw literals, which `strconv.Unquote` does too;
  - `0 <= len` (`:278-286`), the length of a literal (`:264-270`) and of a sum (`:295-305`), `strSlice` with its three conditions and one ensures (`:231-254`);
  - `<` as an order of numbers without more (`MemoryEncoding.scala:24-27`); the zero value is the literal `""`.
  - No literal is folded: `"a" + "b" == "ab"` is unknown in both. Only a constant is folded (`Desugar.scala:561-563`), see T73.
- `"\'"` is an escape for Gobra (`GoLexer.g4`, `ESCAPED_VALUE`) and not for Go's scanner. The lexer refuses such a file, which is allowed.
- **P19: closed.** A comparison of a type that is or has an array is refused if one side is in memory. `c.shared` covers a variable with `@`, `*p`, a field or element behind
  a pointer or slice, and a part of any of these, with parentheses too.
- **Ghost pointers in structs and arrays are now values**, one reference each, as for `*T`. `tySizeZero` answers no for both kinds of pointer, as `TypeHead.scala:200-205` does.
- **Ghost `[]T` and `[]T` are not taken for each other:**
  - assignment, call and return: `feSame` and `feAssignable` have a case for each kind and none across; `feConvertible` neither. `string(g)` and a variadic
    `g...` belong to `[]T` alone (`Convertibility.scala:30`, `ExprTyping.scala:652`), and here too;
  - `x[i:j]` keeps the kind of `x`; of an array it is `[]T`, also in ghost code (`ExprTyping.scala:815-820`);
  - a literal or `make` has the kind that is written. `make([]T, n)` in ghost code is an error, `make(ghost []T, n)` is not (`GhostWellDef.scala:160-163`);
  - a store in ghost code through a `[]T` is an error, through a ghost `[]T` it is not, and the same store in actual code is allowed. By this
    `ghost_pointer/ghost-location-fail01` gives lines 15 and 17, as annotated. `&g[i]` is a `gpointer`;
  - a range over one is an error at the range; `append` to one is an error upstream and has no rule here, so it is refused.
- **No access without a permission.** `g[i]` is read by `heapReadValue`, which asks for it. A store, a literal, `make` and `==` have no lowering for this kind and are refused.
- `own/ghostslices.gobra`, `own/ghostslices_fail.gobra`: each marked line, and no other, is an error upstream by this reading. `own/sized.gobra`: no type error, and no wrong expectation found. The doubtful line was
  `a[0] < 256` for a `uint8`: Gobra checks bounds in arithmetic, not in comparisons (`ExprTyping.scala:513-531`, `:744`), so it is well typed there, though not in Go.
- **T73 (low, no verdict wrong).** `raw_ty_string.go`, `tyConstantString`: its comment promises the value of a named constant, but `c.constString` "knows no names" (`raw_fe_constant.go:345`),
  and REQUESTS 20 passes it the name. Input: `const c = "a" + "b"`, `func f() { assert c == "ab" }`: proved in Gobra, refused here, also after that request. It has to follow the name to
  the expression of its declaration, once, and `constString` must stay as it is, since the typing depends on it. No upstream regression file has a string constant.

**CLEARED at bb43e35 (cf17a00)**, from the typing side: strings, P19 and ghost `[]T`.

### Part 9: heap `9af86cd` and `3011643`, T71

Read: the five places in `raw_heap_cells.go` and `raw_heap_slice.go`, every other `feTypeOf` in the `raw_heap_*` files, and the lowering of `x.(T)` and `m[k]`.

- **T71: closed.** `heapBase`, `heapElementOf`, `heapElemSort`, `heapLeavesOf`, `heapLenCap` and `heapSliceExpr` take the single type first; `heapLocOf`, `heapReadValue` and `heapStoreStmt` did before.
  Those left without `feSingle` get a declared name, a type operand or a literal, which are never a choice.
- **The condition of the value itself is still demanded.** The change is about types only; the reference still comes from `r.value(e, s)`:
  - `x.(*S)`: `typeAssertion` checks the dynamic type under `type_assertion_error:failed_type_assertion` at the assertion, the ids of `InterfaceEncoding.scala:211-214` and
    `VerifierError.scala:512-513`. It is checked in the state of the clause, so `typeOf(x) == type[*S] &&` before it counts. The content is not used without it: `absTypeAssertion`'s term is tied to `x` only where the type is right.
  - `m[k]` of a Go map has no lowering, so it is refused before any cell is named; no zero value is guessed. `d[k]` of a dict demands the key (`map_key_not_contained`), and a pointer from one
    has the sort `pointer` and not `Ref`, which `HeapRefOf` refuses.
- `x.(S).f` for a struct `S` is no location; `heapAddressOf` refuses it if it comes there.
- `controls/pointer-from-interface.gobra`: well typed upstream, and the expectation is right.

**CLEARED at 3011643.**

### Part 10: heap `a645a8d` and `1146b55`, strings in memory and ghost slices

Read: both commits, and what the new keys lead to: `heapStoreStmt`, `heapMakeSlice`, `heapSliceLit`, `heapElements`, `heapSplit`, `heapJoin`.

- **A string cell has one sort everywhere**, `tyStringSort`: in `heapElemSort`, in `heapValueOfSort` (a `collValue`, as `raw_ty_string.go` wants it) and in `heapZeroOf`. The zero is `tyString(r, "")`, the literal `""` with length 0
  (`StringEncoding.scala:65-66`). A stored value of another sort is refused. `s += "x"` on a string in memory is refused, since the sum of cells is for integers only.
- **`[]byte(s)` is not in these commits.** No key `call:conversion:slice` exists, so it is refused, and nothing is stated about `s`. Request 19 is therefore half done; what `StringEncoding.scala:94-160` asks for is still to be read when it is written.
- **Ghost slices go through the same functions as `[]T`**, as upstream has one kind after the desugarer (`Desugar.scala:2943`, `:4001`): `make` and a literal give new cells owned in full, and `g[i] = v` demands the full permission under
  `assignment_error:permission_error`, by the element that `heapElementOf` names for both kinds. Kinds are told apart by the typing, which has run before, so no store through a `[]T` in ghost code comes here.
- **`==`:** of `[]string`, as of every slice, the terms of the slices are compared and not the strings; of arrays of strings, the values, and in memory it is refused (P19). `==` on ghost slices has no key and is refused, also `s == nil`: allowed.
- `controls/ghost-slice.gobra`, `controls/string-in-memory.gobra`: well typed upstream, with the lines as the README says. The ghost function has no `decreases`; that is no error with the configuration of the comparison (`disableCheckTerminationPureFns`, `COMPARISON.md:53`).
- `strings0`, line 34 (`s@ := "test"`, `getStr(&s)`): the string part can be lowered now; the file waits for its conversions, as the README says.

**CLEARED at 1146b55.**

### Part 11: 40 correct files of `features/`, native-parity-next `93ce0aa`

The question was: does a file that is well typed upstream (`verified` or `verification-failure`) get a type error here? The files were chosen for what is likely to go
wrong: interfaces and embedding, constants, contexts of literals, ghost fields and types, variadic calls, imports. Traced by hand from the parsed file on, through `feCheckIn`, the handlers and
`separate`. That the parser accepts them is taken from `KEYS.md`. `examples/` and `issues/` are the types lane's. Files that lane had traced already (`iota-simple-01` and the like) were left out.

**No false type error in any of the 40.** By this reading 33 pass the checker, and 7 are refused by it, marked R. Refused later, by the lowering, is not counted.

| Directory | Files |
|---|---|
| `interfaces/` | `boxAndUnbox1`, `comparable1`, `embeddedInterfaces1`, `embeddedInterfaces2`, `embeddedInterfaces3`, `embeddedInterfaces5`, `multipleInterfaces1`, `nonEmptyInterface1`, `predicateWithInterfaceParam`, `safeTypeAssertion1`, `typeOf1`; R `nonUniqueInterfaceMembers` (T74), R `pointerAndTypeImplementing` (T75) |
| `structs/` | `literals`, `cyclic-struct-def-check`, `structs-simple1`, `structs-simple5`; R `literals2` (`any`) |
| `global_consts/` | `global-const-1`, `-4`, `-5`, `-8`, `-10` |
| `integers/`, `runes/` | `bitwise-or-assign`, `integer_ghost_type`, `bitwise-operators-fail1`, `type-equality` |
| `globals/` | R `globals-exclusive-simple01` (`mayInit`), R `impl-shorthand-simple01` (global variable) |
| `ghost_field/`, `ghost_type/` | `ghost-embedding-simple01`, `ghost-field-comparison-simple01`, `ghost-field-interface-simple01`, `ghost-type-decl-simple02`, `ghost-struct-comparison-simple01` |
| `variadic/`, `make_and_new/` | R `variadic-simple1` (`Set(s...)`), `make1`, `new` |
| `import/` | `constant_import/main`, `struct_import/main`; R `method_import/main` (`(*(b.Rectangle)).Area(&r)`) |

Places that looked doubtful and are right:

- `x != 42` for an interface `x`: the constant stays untyped, and an untyped constant implements `interface{}`.
- `x := x.(myInt)` with a parameter `x`: the body shares the scope of the parameters, so it is an assignment to `x`, which its type allows. The same makes `ret := make(..)` in `make1` set the result.
- `const InterfaceUp InterfaceState = "up"`: `constantLine` asks upstream's question, constant to value and through the named type.
- `perm(1 / iota)`, repeated on later lines: evaluated with the `iota` of the line, never with 0.
- `f3(multipleInt())`, `Print()` and `h(1)`: `feAssignableAll` has a case for each.
- Three `mem` in one interface and those it embeds: the one that is least deep hides the others, and no duplicate is reported.

Two refusals that `KEYS.md` does not list. Both are allowed and cost a verdict only:

- **T74 (low).** `raw_abs_interface.go:409`, `(*absInterface).method`: an interface is refused if any member has the name of something in the package, whether or not a contract uses that name.
  Input: `type A struct{}`, `type I interface { A() }`. `nonUniqueInterfaceMembers` has no contract in its interface. Refuse only where a contract reads such a name.
- **T75 (medium).** `raw_fe_walk.go:633`, `selection`: `p.m()` with `p *T` and `func (x T) m()` is refused ("this way to call a method on a pointer"). It is common Go and well typed upstream (`MemberResolution.scala:273-292`:
  the set of `*T` has the methods of `T`). Input: `type t uint64`, `func (x t) bar() int`, `func f(x *t) { x.bar() }`; `pointerAndTypeImplementing:32`. The lowering has to read `*p` first, with its permission, so typing alone does not close it.

What this does not show: the files are upstream's own tests, mostly small, and the reading covers the paths they take and no others.

### Part 12: flow `8ea672c`, and its correction `94634c4`: what `func main` requires

Read: both commits, `demand`, `exhale`, `finish`, `demandsOnly`, `lowerInto`, and where the package lane and the raw lanes start; against `Desugar.scala:3590-3617` and `:3758-3790`, `Ast.scala:913-930`,
`VerifierError.scala:292` and `DefaultErrorBackTranslator.scala`.

- **The rule is upstream's.** The obligation exists for the verified package only, if it is named `main` and has a function `main`. `requires` and `preserves` both count (`pres`, `Ast.scala:924-927`), in order. Whether the body is there or `trusted` does not matter.
- **Nothing is assumed.** Upstream assumes the package invariants there. A package with an invariant, a global variable or an `init` is refused before, so less is never assumed without a refusal.
- **Id and place.** `main_pre_error:assertion_error`, or `:permission_error` for a predicate, at the expression of the clause and not at `requires`, as upstream has it (`visitSpecification` gives the clause's expression). A clause over two lines is reported at its start.
- **What is left out of the obligation is asked elsewhere.** `demandsOnly` drops the checks that a clause has a value. They are made with the contract of `main`, on which the obligation depends, so the package is not proved without them.
  For `requires 1/0 == 1` upstream should report the line a second time, under `main_pre_error`; here it is reported once. The file fails in both.
- **The name** `main.main.requires` cannot be that of a method: `requires` is a keyword.
- **The other lanes refuse.** The package lane goes on to the shared path, and `LoadGobraSnapshot` refuses before any raw lane sees the tokens. `rawMainRequires` finds `requires` and `preserves` outside braces up to the next declared function.
  With `94634c4` a clause of a method no longer counts for `main`. The comment "can only refuse more" then holds only while no raw lane reads a function literal or type inside a contract; the scan ends a clause at one that looks like a declaration.
- **T76 (low, a wrong error).** `raw_flow_init.go`, `flowMainFunction`: a ghost `main` gets the obligation. Upstream looks for a `PFunctionDecl` among the members, and `ghost func main()` is a `PExplicitGhostMember` around one (`Desugar.scala:3760-3762`, `Ast.scala:960`), so it has none.
  Input: `package main`, `ghost`, `requires false`, `decreases`, `func main() {}`: verified in Gobra, `main_pre_error` here. Skip `fn` if `c.f.ghost[fn]`. Go has no such program.

No file of `regressions/` has a `package main` whose `main` requires something or is ghost, so none shows a difference.

**CLEARED at 8ea672c, and at 94634c4.**

### Part 13: abstraction `10045a9`, `fbeddf4` and `8df3524`, names in the contracts of an interface (E2, T74); `71358c3`, request 23

Read: `(*absInterface).method`, `absRegular`, `absNamesIn`, `feChildren`, `lookup`, `unqualified`, the controls; against `NameResolution.scala:168-184`, `:225-318`, `:402-448` and `MemberResolution.scala:390-420`.

- **T74: closed.** Nothing is refused for a name that a contract does not use, so `nonUniqueInterfaceMembers` and `issues/000229` pass this place.
- **The order is upstream's for the names of the package:** what the package declares, then imports with a dot, then the members of the interface, then constructors and domain functions (`level0` to `level3`). Parameters and results are in an inner scope and come before all.
  Types in a signature were typed before the members are visible, so `S() S` means the type.
- **`absRegular` tells the two kinds of function apart correctly.** The parser gives every declared function a specification, also an empty one (`raw_fe_parse.go`), and a domain function gets a `FuncDecl` of its own that is never entered in `c.f.specs` (`raw_th_domain.go:86`).
  A name declared twice counts as regular, as `MultipleEntity` does.
- **`absNamesIn` misses no name:** `feWalk` goes through triggers, matches, closures and bound variables. It can find too many, such as a selected field; that only makes a member visible that nothing looks up.
- **T77 (medium, older than this commit; closed in `c4cdc70`).** Gobra's predeclared names are in `level0` too (`initialEnv`): the functions `append`, `copy`, `close`, the predicates `PredTrue`, `Invariant`, `IsChannel`, `SendChannel`, `RecvChannel`, `Closed`, `ClosureDebt`, `Token`, and the basic types;
  `any`, `error`, `panic` and `EstablishInvariant` are in `level1`. So they come before a member. Here `c.pkg[name]` is nil for them, `absRegular` says no, and the member is taken.
  Input: `type L interface { pred Token(); requires Token(); f() }`: `Token` is the built-in one for Gobra and not the member; here the contract means the member and may be proved.
  Fix, in the loop of `method`: refuse if `feForeign[name] || feBasic(name) != nil`. No interface in upstream's tests has such a member.
- **T78 (low, frontend).** `lookup` (`raw_fe_check.go:131`) takes a constructor or a domain function of the package before a name of an import with a dot; upstream takes the import (`level1` before `level3`). `method` corrects this for members of the interface only.
  Input: `import . "q"` with a function `low` in `q`, and `ghost type tree adt { low { value int } }`: `low(1)` is the function in Gobra and the constructor here. Refuse where both exist.
- **`71358c3`, request 23: right.** `tyInsideBefore` compares lengths of paths of the same kind: the method is at depth `len(path)`, and a member from inside at its chain's length or deeper. Only a strictly shorter path goes on; the same depth is still refused. A `T` whose own method is not in the set still asks `tyFromInside`.
  On the lane it is `93f1c66`, the same change, and `tyInsideBefore` of the types lane is there (`raw_ty_struct.go:362`).
- **Names that mean something else than before `8df3524`:** a member with the name of a dot import was the member and is the import now. A member with a name of the package was refused; now the name is that of the package, or the member's if the other is a constructor or a domain function. No other name changes, since a member that no contract names was never looked up.

**CLEARED at 93f1c66** (`60f2bec..93f1c66`, the lane's own commits), **and at c4cdc70**, which refuses a contract with a predeclared name that is also a member (T77). It names all of `initialEnv` and the four of the built-in package. It refuses `x.Token()` in such a contract too, which costs a verdict only.

### Part 14: 40 files of `features/` with type errors, native-parity-next `2493afb`

The question was: does each file get an error on every annotated line, and on no other? The files are from the first group of `FIRST_RUN.txt` and had not been traced in "Upstream files traced".
Chosen are those with several rules or several errors, where one error may hide or cause another. Traced by hand through `feCheckIn`, the handlers and `separate`, and for the last file through the parser.
Looked at as well: whether something refuses the file, since a refusal comes before the errors.

**All 40 agree: 109 annotated lines have their error, no other line has one, and nothing refuses a file.**

| File | Lines | Rule |
|---|---|---|
| `channels/channel-fail1` | 10, 13, 17, 21 | no such member for this direction; `chan<-` and `<-chan` are not assignable to `chan` |
| `channels/channel-fail3` | 9, 15, 17, 25, 27, 29, 32, 34, 36 | no such member |
| `channels/channel-fail7` | 8 | redeclared built-in predicate |
| `global_consts/global-const-2` | 11 | not constant |
| `global_consts/global-const-3` | 11 | not constant |
| `global_consts/global-const-6` | 7 | cyclic constant |
| `global_consts/global-const-7` | 8, 10, 12 | cyclic constant, at each |
| `global_consts/global-const-9` | 7, 11 | divisor 0; `i0` with `iota` 0 only |
| `ghost_field/ghost-field-ghost-type-fail01` | 10 | actual field of a ghost type |
| `ghost_field/ghost-embedding-fail01` | 21, 33, 38 | ghost embedding; ghost code writes an actual field, also a promoted one |
| `ghost_field/ghost-field-map-fail01` | 24, 26 | map key with a ghost field |
| `ghost_field/ghost-field-fail01` | 22 | ghost code writes an actual field |
| `ghost_field/ghost-field-interface-fail01` | 52 | a struct with a ghost field in an interface |
| `ghost_members/ghost-method-fail01` | 14, 20 | actual method with a ghost receiver |
| `ghost_type/ghost-type-decl-fail01` | 7, 9, 14, 19 | kind of the type and of its declaration, or of the parameter, differ |
| `ghost_type/ghost-type-decl-fail02` | 18, 23, 28, 33 | kind of the type and of its declaration, or of the parameter, differ |
| `ghost_type/ghost-type-decl-fail03` | 7, 9, 11, 13 | kind of the type and of its declaration, or of the parameter, differ |
| `ghost_type/ghost-struct-type-fail01` | 9, 14, 19, 24 | kind of the type and of its declaration, or of the parameter, differ |
| `ghost_type/ghost-struct-type-fail02` | 15 | ghost argument for an actual parameter |
| `ghost_type/ghost-struct-comparison-fail01` | 18, 20, 46, 48 | types not assignable, `==` and `===` |
| `integers/int-assign-fail1` | 10, 14, 22, 29 | redeclared `int64`; types do not fit |
| `integers/int-assign-fail2` | 10, 19 | `int` with `uint16` |
| `integers/int-bounds1` | 8, 14, 19 | constant out of bounds |
| `integers/int-sizes1` | 109, 112 | argument of another integer type |
| `integers/integer_bitwise_rejected` | 10, 17, 24, 31, 38, 45, 52 | bit operations and shifts on `integer` |
| `integers/integer_ghost_type_fail1` | 8 | actual variable of a ghost type |
| `integers/bitwise-operators-const-fail1` | 11, 15, 19, 23, 27, 31, 35, 39, 43, 49 | bounds, shift counts, types that do not merge |
| `arrays/array-index-fail4` | 8 | index out of bounds |
| `arrays/array-ownership-fail1` | 9 | `&` of what is not shared |
| `arrays/array-literal-fail12` | 8 | overlapping keys: the second element has index 1 for Gobra |
| `slices/slice-boundschecks1` | 9, 15, 22, 28, 34, 41, 48 | constant bounds |
| `slices/slice-boundschecks3` | 9, 15, 21, 28 | constant bounds |
| `slices/slice-array-pointer-endpoint-fail1` | 11, 13, 19, 21, 27, 29 | constant bounds; array not addressable |
| `loops/loops-ghost-fail1` | 9 | ghost condition of an actual loop, at `for` |
| `loops/loops-break-label-fail1` | 9 | unknown label |
| `loops/range-fail3` | 11 | `uint` element for an `int` variable |
| `opaque/reveal-fail1` | 14 | `reveal` of a function that is not opaque |
| `blank_identifier/blank-identifier-fail1` | 10 | `_` as a value |
| `assign-such-that/impure-rhs` | 17 | impure call after `:|` |
| `quantifiers/exists-fail3` | 7 | parser: a trigger ends in a comma |

Places that looked doubtful and are right:

- `perm(1/0)` as a constant: the division is an untyped constant without a context, so nobody computes it before `constantLine` finds the divisor 0. The refusal "a constant division by zero" is not reached.
- `func int64(x int32) int64`: the name is reported once, and `int64` as a type still means the basic type, because `feBasic` is asked before the names of the package.
- The lines of a `const` block are checked one by one only if all their expressions are typed. In `bitwise-operators-const-fail1` each expression has its own error, so nothing is lost; in `global-const-9` all are typed.
- `s.actualEmbeddedField = 42` in ghost code: the location is behind a `*T`, whatever is embedded on the way. `s.ghostEmbeddedField = 42` is allowed, since the field is ghost.
- A function whose contract has an error still has its body checked (`channel-fail1`, lines 13 and 21).
- `return (1 & 3) | (8 >> 1)` as an `integer`: constant operands are not "of type `integer`", so there is no error.

With Part 11 and "Upstream files traced" this makes 119 files read. In none did a type error stand on a line without one upstream. The agreement is by reading; the lines were not compared by a run.

## The limit on promoted members

Asked: a field `m` at depth 1 does not hide a method `m` at depth 2, while upstream takes the
union of both sets. **Upstream does not.** There are two separate sets: `structMemberSet` has
fields and embedded fields (`I/resolution/MemberResolution.scala:64-68`), and
`addressableMethodSet` and `nonAddressableMethodSet` have methods and predicates (`:272-291`).
`tryDotLookup` (`:346-373`) asks for a method first, at any depth, and looks for a field only
if both method sets have none. The struct check reports duplicates inside each set, never
between them (`I/typing/TypeTyping.scala:119`).

    type A struct { B; m int }
    type B struct { C }
    type C struct { x int }
    func (c C) m() int { return 1 }
    type S struct { A }        // s.m: field at depth 1, method at depth 3

Go takes the field. Upstream takes the method, whatever the depths, and reports no duplicate.

- At `54212bb` the core asks for a method first too, so once T2 is fixed native and upstream
  choose the same member, also at equal depths. The limit was no difference.
- At `ac97bc7` `tyMember` refuses such a file. That is sound but costs a verdict for no reason,
  and its comment ("union is over fields and methods together") is wrong. **Remove the
  refusal.** While T2 is open it is never reached.
- What does differ is two *methods* of one name at one depth: T10.

## Findings

(a) type error on what upstream accepts, (b) upstream's error is missed, (c) wrong line,
(d) guessed instead of refused. Severity: *blocker* stops the build or crashes, *high* gives a
wrong verdict on plausible code, *medium* needs an unusual program, *low* a contrived one.
All are open unless marked.

### Blockers

**T1. Does not compile.** types, `F/raw_ty_expr.go:218,223,228`. `lc, _ = feConstInt(..)`, but
`feConstInt` returns one value (`F/raw_fe_constant.go:151`). Also found by the review lane.

**T4. Crash on a call without exactly one result.** types, `F/raw_ty_expr.go:109` (index), `:192`
(slice), `:301` (len), `:331` (cap), `:428` (`*x`). `feSingle` of a tuple is nil, `feUnder(nil)` is nil,
and `u.Kind` panics; `guarded` passes on every panic that is not a `feStop`.
Input: `func g() (int, int)`, then `x := g()[0]` or `len(g())`. Upstream: `type_error`
(`I/typing/ExprTyping.scala:427`, `:594`, `:457`, `:605`, `:52`).
Review found the first three; `cap` and `*x` are the same.

### High

**T2. (a) No promoted method is ever found.** types, `F/raw_ty_struct.go:365-373`. `method` takes
`feUnder` of the embedded type, which removes the name, and then demands `Kind == "named"`. It
returns nil for every type, so the hook always answers "none", and `tySelection` reports
"got unknown identifier" at `:231`. Input: `R/issues/000042-2.gobra:47`, `x.IncPath()` with
`IncPath` on `*Base` and `Base` embedded. Upstream expects the file to verify; native, as far as I
can follow it, reports a type error on line 47. Upstream: `MemberResolution.scala:241-291`.
Fix: take off one pointer, then compare the type itself, without `feUnder`.
Two more cases then still give the false error, and should at least be refused: a method of an
embedded *interface*, and a promoted *predicate* (`absSelect` asks only for the type's own).

**T3. (b) The inside of a nested literal is not checked.** frontend, `F/raw_fe_walk.go:394-401`.
A literal without a type gets the element type recorded, and only its operands are typed. No `lit:` rule
runs for it, and the rule of the outer literal sees the recorded type, which always fits.
Input: `x := [][2]int{{1, 2, 3}}`, or `[]T{{true}}` with `T struct{ f int }`. Upstream recurses:
`I/property/Assignability.scala:175` and `:178-277`, error at the outer literal. A program with such
an error passes as well typed.

**T5. (b, d) A selection on a value that is no struct loses its error.** types,
`F/raw_ty_struct.go:223-227`. It returns `feUnknown` and says that the dispatcher then refuses.
It does not: `selection` returns the answer as it is (`F/raw_fe_walk.go:567-568`), and `guarded` refuses
only nil. The core's own error and its refusal for `adt` and `domain` (`:575-582`) are now
dead code. If the file has no other error, `unexplained` refuses it. If it has one, the
file is decided with an incomplete list. Input:

    func f() {
        x := 5
        y := x.g          // upstream: type_error, IdTyping.scala:23
        var b bool = 1    // the only line native reports
    }

Fix: report at the name for the kinds that have no members, and refuse the others.
The review lane's version, that every *method* ends here, is **closed**: methods are asked for first.

**T7 (F31). (a, b) `var x = 5` has type `integer` upstream, `int` here.** frontend,
`F/raw_fe_walk.go:1086-1093`, `want := feInt`. Upstream gives no context (`ExprTyping.scala:972`), so the
literal and then `x` stay untyped. Confirmed. `var x = 5; var y int8 = x` and
`var x = 9223372036854775808` are errors only here; `var x = 5; y := x & 1` is an error only
upstream (`:535`). `x := 5` is `int` in both (`:943-950`). Fix: `var want *feType`.

### Medium

**T6. (a, b) Pointers made in ghost code are actual pointers.** types, `F/raw_ty_expr.go:355` (`new`)
and `:453` (`&x`). Upstream: `GhostPointerT` for `new` in ghost code and for `&` of a ghost location
(`ExprTyping.scala:863`, `:836`). Input: a ghost function with result `x *int` and body `x = new(int)`,
an error upstream (`R/features/ghost_pointer/pointer-creation-fail01.gobra:14`), accepted here;
`ghost var p gpointer[int] = new(int)` is the reverse. Nobody in this tree registers `type:gpointer`, so files that write
it are refused, but the first input needs no such type. Refuse both in ghost code until modelled.

**T8. (a) A ghost struct loses its embedded fields.** frontend, `F/raw_fe_walk.go:174-198`. The core adds
fields per name, so an embedded one adds nothing. It used to refuse that; now the refusal is
off because `type:struct` is registered, but nobody registers `type:ghost struct`. Input: `ghost type G ghost struct { T1 }`,
then `g.T1` or a literal `G{T1{1}}`: false errors. Upstream: `TypeTyping.scala:222-241`. Duplicate
members of a ghost struct are missed for the same reason.

**T9. (b) Type rules run before later types are known.** types, `F/raw_ty_type.go:118` and
`F/raw_ty_struct.go:97`, called while `collect` fills `Decl.Under` in source order
(`F/raw_fe_check.go:357-371`). For a name declared further down, `feUnder` is `feInvalid`, which counts as
comparable and as no struct. Input: `type M map[K]int` above `type K []int`; upstream reports the map
(`TypeTyping.scala:58`), native nothing. The same for a duplicate member through an embedded
type declared later. Fix: run these checks in `Resolve`.

**T10. (b, c) Duplicate members are missed.** types, `F/raw_ty_struct.go:97-188`. Upstream also reports
duplicates of `addressableMethodSet` at the struct (`TypeTyping.scala:119`), and `union` never drops a
duplicate again (`I/resolution/AdvancedMemberSet.scala:39`). So
- two embedded types with one method name are an error at the struct even if nobody calls it;
  native has none there, and at a call an unknown name on another line;
- two embedded types with one *field* name are an error even if the struct has a field of that name
  itself. `tyRanks` starts counting again at the smaller depth and accepts it, as Go does.

**T11. (a) `shared` misses pointers.** frontend, `F/raw_fe_walk.go:594,596`. `feUnder(c.typeOf(x.X))` without `feSingle`:
for a map element the kind is `single`, so `&m[k].f` with `map[int]*T` and `&m[k][0]` with `map[int][]int`
are errors here only. The same function does not see an embedded *pointer* on the way to a promoted
field: `&x.f` with `f` from an embedded `*Base` is shared upstream (`I/property/Addressability.scala:74`, `:120-125`).

**T12. (b) Rules that look through a name where upstream does not.** types. Upstream matches the
exact type in these places, so legal Go is a `type_error` there and accepted here:

| Input | Native | Upstream |
|---|---|---|
| `type A [3]int; var p *A`: `p[0]`, `p[:]`, `len(p)`, `cap(p)` | `raw_ty_expr.go:109,197,302,332` | `ExprTyping.scala:380,447,589,601` |
| `type P *int; var p P`: `*p` | `:427-436` | `:50-52` |
| `type T int; var i T`: `s[i:]`; also `s[m[k]:]` | `:182` | `:437-457` |
| `m[k]` with an unnamed element type, in `len`, `cap`, `[:]` (T24) | same lines | `:436`, `:587`, `:599` |
| `gpointer[[3]int]` in `[:]`, `len`, `cap` | same lines | `:447`, `:589`, `:601`, actual pointers only |
| `[]uint8("abc")` and `string(b)` with `b []uint8` | `raw_fe_types.go:484` | `I/property/Convertibility.scala:30-31`: `Byte` only, a different object from `UInt8` |

**T14. (b) An integer constant where a named interface is wanted.** frontend, `F/raw_fe_arith.go:66`. Upstream takes the
default type only if the wanted type *is* an `InterfaceT` (`ExprTyping.scala:926`); a declared one is a
`DeclaredT` and gives "not assignable" (`:739`). Input: `type I interface{}; var x I = 5`, accepted here.

### Low

- **T13. (b)** types, `raw_ty_expr.go:193,274`. `[3]int{1, 2, 3}[:]` is accepted. Upstream asks for
  `addressable`, not `effAddressable`, when slicing (`ExprTyping.scala:439`). Use `c.shared`.
- **T15. (b)** frontend, `raw_fe_arith.go:331-336`. `s++` with a string `s` gives no error. Upstream types the
  literal 1 in the place of a string (`ExprTyping.scala:956`, `:739`).
- **T16. Constants**, frontend, `raw_fe_constant.go`:
  - (b) `:106`: upstream asks the other way round, constant type to value type (`MemberTyping.scala:107-108`).
    `const a int = 1; const p perm = a` is an error only there.
  - (b) `:242`: `>>` of a value of a named unsigned type is no constant upstream (`ConstantEvaluation.scala:130-148`);
    neither is `integer(5)` (`:88-91`, `PIntegerGhostType` is no `PIntegerType`). Both are evaluated here.
  - (b) `:68-70`: a constant with a declared type stays valid upstream if its value has an error
    (`IdTyping.scala:68-70`), so later errors in its uses are reported. Here they are silent.
  - `:248`: `uint64(8) >> 64` is 0 here and 8 upstream, whose `>>>` on a JVM long counts modulo 64
    (`:145`). Refuse a count above 63.
- **T17. (a, c)** frontend, `raw_fe_walk.go:334`. `[...]uint8{300}` is an error here only: a literal of implicit size gives
  its elements no context upstream (`ExprTyping.scala:1084-1092`). For `[...]bool{1}` the error is at the element, not the literal.
- **T18. (a)** types, `raw_ty_lit.go:190-198`. `seen[s] = true` also runs for a key that is no constant, with `s == ""`. So
  `map[string]int{x: 1, "": 2}` is a false error. And a key that is a plain name is not evaluated
  upstream (`Assignability.scala:332-335`): `map[int]int{A: 1, B: 2}` with equal constants is accepted there.
- **T19. (c)** types, `raw_ty_expr.go:506,512,518`. The errors of a comparison are at the operator. Upstream has them at the start of
  the left operand, and for `<` at the operand itself (`ExprTyping.scala:487-499`). It matters if the
  comparison goes over several lines.
- **T20.** types, `raw_ty_struct.go:379-394`. The needless refusal at `ac97bc7`; see "The limit on promoted members".
- **T22. (a, b)** types, `raw_ty_type.go:138`: a map key that is a ghost struct *without* ghost fields is
  reported, but upstream looks only for fields declared ghost (`TypeTyping.scala:123-135`, `NameResolution.scala:77-80`).
  Frontend, `raw_fe_types.go:450-456`: a struct with an embedded `*B` is comparable here even if `B` has a slice;
  upstream looks at the promoted fields too (`Comparability.scala:44-48`).

### Collections, `raw_coll_types.go` and `raw_coll_typing.go` at `7565b8d`

**T21, handed over by the review lane: closed except for two points.** Checked at `7565b8d`:

| Point | State |
|---|---|
| `return c.refuse(..)` does not compile | closed: every place refuses and then returns `feUnknown` |
| mixed keyed and unkeyed elements of a sequence | closed: an unkeyed element has the index of its position, as in `Assignability.scala:347-353` |
| errors at the key or element | closed: all at the literal |
| "key appears twice" in a dictionary | closed for integers and Booleans, **open for strings**: `collConstKey` (`:296-308`) has no string case, though its comment names it. `dict[string]int{"a": 1, "a": 2}` is an error only upstream (`Assignability.scala:336-341`) |
| type of `xs ++ ys` | closed: the merged type, as `GhostExprTyping.scala:342-348` |

The second open point is new with the fix: a key that is a plain *name* is not evaluated upstream
(`Assignability.scala:332-335`), so `dict[int]int{A: 1, B: 2}` with equal constants is a false error (a, low; as T18).

**T23. (a) High. `x elem m` for a Go map is a type error.** `:348-352`. `collOf` knows no `gomap`, so the
handler reports "expected a ghost collection". Upstream compares `x` with the key type
(`GhostExprTyping.scala:170`). `R/features/maps/maps-simple1.gobra:57` (`3 elem m`) and
`R/issues/001081.gobra:45` (`b elem m`) are correct files. An ADT on the right is accepted too (`:171`).
Fix: `feGhostComparable(left, u.Key)` for `gomap`, refuse `adt`.

**T24. (a) High. Indexing what came out of a map or dictionary.** `:494-498`, `:513-517`. `m[k]` has the kind
`single`. The walk looks through it to choose `index:seq` (`raw_fe_walk.go`, `kindOf`), but `collOf` does
not: `feUnder` of a `single` around an unnamed type gives the `single` back. So `m[k][0]` with
`dict[int]seq[int]`, and `d[a][b]` with `dict[int]dict[int]int`, are reported. Upstream takes them
(`ExprTyping.scala:375`, `Single(base)`). Fix: `feSingle` first, **in the two index handlers only**. For `len`, `elem`, `++`,
the set operators, updates and slices upstream does not look through it either, so
there the error is right: `len(m[k])` is a `type_error` upstream if the element type has no name.
`tyLen`, `tyCap` and `tySlice` of lane/types do look through it and accept `len(m[k])` with
`map[int][]int` (b, medium, added to T12).

**T25. (a) Medium. An index of a named type.**
- `:499`, `xs[i]` with `type I int`: `collInt` does not reduce the name. Upstream reduces it for an index (`ExprTyping.scala:374`).
- `:518`, `d[k]` with `type K int` and `dict[int]int`: upstream tries the reduced type as well (`:417-419`). `tyMapIndex` does.

In ranges, slices and updates upstream wants the integer type itself (`GhostExprTyping.scala:195`, `:284`,
`ExprTyping.scala:442`), and so does this file. `xs[m[k]]` has the first problem too.

**T26. (a) Medium. `==` asks for more than upstream.** `:477`. The extra condition `collMerge(lt, rt) == nil` is not
in `comparableTypes` (`Comparability.scala:18-29`). `typeMerge` has no case for `option`, so
`o == some(5)` with `o option[int]` is an error only here: `some(5)` is `option[integer]`, which is
assignable but does not merge. The same for `set[I]` against `set[int]` with an interface `I`. No upstream file found
that writes it. Fix: drop the condition.

**T27. Low.**
- (a) `:383`: `x # d` for a dictionary is reported; upstream types it with the element type (`:176-181`). Refuse, as `elem` does.
- (a) `:192`: a sequence key that is a constant of a named type is reported. Upstream asks only for a constant.
- (a) `:613`: `len` of a dictionary needs no pure operand upstream (`ExprTyping.scala:588`).
- (a) `:645`: `dict(x)` with `x` out of a map, `map[int]map[int]int`: `u` is the `single`; upstream has `Single(_: MapT)` (`:243`).
- (b) `:633-639`, `:699`: `seq(a)` and `get(o)` accept a named array, slice or option; upstream looks at the type itself (`:150`, `:207-212`).

**T28. Refuses every `none[T]`. High for coverage, no wrong verdict.** `:666-671`. The parser puts the type of `none[T]`
in `Type` and leaves `Args` empty (`F/raw_fe_expr.go:264-272`). `collNone` asks for one element of `Args`, so it
refuses every file with `none`, 11 upstream files, among them the pinned `options-fail2`. The table in the lane's
REQUESTS.md has `Args: [T]`, which is not what the parser does. Fix: read `f.Type`. Still so at `c25bb54`.
The lowering's `collNoneValue` should be checked for the same.

**Coverage, not an error.** Nobody registers `domain(m)` and `range(m)`, so every file with them is refused.
The typing of `acc` has no key either at this commit. Those two refusals hide T23 in `maps-simple1.gobra` and
`001081.gobra` today; it becomes a false type error as soon as they are lifted.

**Agrees**, apart from the above: the five types, literals, ranges, `elem` and `#` on `seq`, `set`, `mset`, the
four set operators with the left type as result, conversions and their operand types, updates, slices, `len`, `none`, `some`.

### Abstraction: `raw_abs_typing.go`, `raw_abs_interface.go`, `raw_abs_channel.go` at `1d663c5`

No blocker, and nothing that lets a wrong program of a common kind pass.

**T29. (a) Medium, hidden by T2. A type that has its method from an embedded field.** `raw_abs_interface.go:239-246`.
`absMemberOf` gives nil for a method with a pointer receiver unless the type itself is a pointer. For a promoted method
that is wrong twice: with an embedded `*B`, `S{b}` has the methods of `*B` in Go too; and with an embedded `B` Gobra
accepts it, though Go does not (`MemberResolution.scala:264-270`, `receiverSet(ActualPointerT(t)).deref`). So `var i I = S{..}`
becomes "has no member" as soon as `tyMember` finds anything. Apply the test only if the method is not promoted.
- A struct that embeds an *interface* gets its methods upstream (`:266`) and has none here, so
  `type S struct { I }` does not implement `I`: the same false error today. Refuse until modelled.
- `n.fn.Recv.List[0]` crashes if the hook ever returns a method of an interface. The core expects that it may
  (`raw_fe_walk.go`, "a method of an embedded interface").

**T30. (b) Medium. Six more names are taken.** frontend, `feForeign` in `F/raw_fe_check.go:129`. Upstream puts the built-in
predicates of channels into the root scope with the other built-in names (`I/resolution/NameResolution.scala:168-183`), so a package member called
`IsChannel`, `SendChannel`, `RecvChannel`, `Closed`, `ClosureDebt` or `Token` is a duplicate identifier there
(`:217-221`). `type Token struct{}` is legal Go and passes here. Add them to `feForeign`: refused, not reported. No upstream file declares one.

**T31. (b, c) Low.** `raw_abs_interface.go:301-304`. Two own members with one name are reported at the `interface` line only.
Upstream also reports each of the two names (`NameResolution.scala:252-253`, `IdTyping.scala:24`).

**T32. (b) Low.** `raw_abs_channel.go:38-46`. A channel out of a map, `<-m[k]`, `m[k] <- v` and `close(m[k], ..)`, is accepted.
Upstream wants the channel type itself (`ExprTyping.scala:471`, `StmtTyping.scala:62`); the same matter as T24.

**T33. (a) Low.** `raw_abs_channel.go:158-167`. `go close(c, 1, 2, P{})` is reported as not executable. A call of a built-in function
is executable (`Executability.scala:15-21`). Refuse it.

**T34. (a) Low.** `raw_abs_typing.go`, `absSignature`: a variadic parameter of a predicate *in an interface* is reported. Upstream
checks only declared predicates (`GhostMemberTyping.scala:22-28`).

**T35. (a) Low.** `raw_abs_typing.go`, `absSelect`: `T{}.P()` with a pointer receiver is reported. A literal is effectively addressable
upstream (`Addressability.scala:20-23`).

**T36. (b) Medium. Nobody checks where a variadic parameter may stand.** frontend, `function` in `F/raw_fe_check.go:592-665` and `signature`.
Upstream reports every variadic parameter that is not the last one (`MemberTyping.scala:25`, `:33`, `:115-118`) and any in a pure
function or method (`GhostMemberTyping.scala:67`, `:94`). `func f(a ...int, b ...int)` and `pure func g(...int) int` pass here.
Seen in `R/features/variadic/variadic-fail1.gobra:33-45,56`. That file itself is refused for another reason (`Set(1...)`), so
no wrong verdict there today. Still so at `c108717`.

Refused where upstream reports, which is allowed: an amount in `acc(P(x), e)` that is no permission. The comment
says upstream has no rule for it. It has one in an assertion (`GhostExprTyping.scala:94-95`; `visitAccess` always makes a
`PAccess`), not in `fold` and `unfold`.

**Agrees**: the choice between predicate constructor and literal, as `PredicateConstructorRewriter` in `Parser.scala`
decides it, also for interfaces; constructors with holes; instances and the purity of their arguments; `fold`, `unfold`,
`unfolding`; receivers; all members of channels with their directions and types; `make` and `close`; embedded, recursive and redeclaring
interfaces; `implements` with aliases; which types may be in an interface; the termination rule. Not compared: the ghost separation of
`close`, and the shape of proof bodies, which can only refuse.

## Upstream files traced

By hand through the shared path at `7565b8d`: parser, `feAdmit`, checker, `separate`. Not followed: whether the
package loader, which has the first try, really refuses these files. If it understood one, its answer
would count. "Agree" means that the source gives a `type_error` on exactly the annotated lines.

All from the collections lane's pinned typing files, the first 14 in its order. Paths are under `R/features/`.

| File | Annotated | Rule that reports it | Result |
|---|---|---|---|
| `multisets/multiset-cardinality-fail2` | 9 | set operator: `mset` and `set` do not merge | agree |
| `multisets/multiset-contains-fail2` | 11 | `elem`: not comparable | agree |
| `multisets/multiset-contains-fail3` | 10 | unknown name `m` | agree |
| `multisets/multiset-contains-fail6` | 8 | `elem`: not comparable | agree |
| `multisets/multiset-convert-fail1` | 8 | `mset(int)` | agree |
| `multisets/multiset-convert-fail12` | 8 | `mset(set)` | agree |
| `multisets/multiset-convert-fail2` | 9 | `mset(set)` | agree |
| `multisets/multiset-convert-fail3` | 8 | `union` does not merge | agree |
| `multisets/multiset-convert-fail4` | 8 | literal: element not assignable | agree |
| `multisets/multiset-convert-fail7` | 8 | the same for `seq` | agree |
| `multisets/multiset-intersection-fail1` | 8 | does not merge | agree |
| `multisets/multiset-intersection-fail2` | 8 | does not merge | agree |
| `multisets/multiset-literal-fail11` | 8 | literal: element not assignable | agree |
| `multisets/multiset-literal-fail12` | 9 | keys in a multiset | agree |
| `options/options-fail2` | 10 | none: refused, T28 | **undecided** |
| `options/options-fail3` | 10 | assignment | agree |
| `sequences/seq-append-fail1` | 9 | `++` does not merge | agree |
| `sequences/seq-contains-fail5` | 9 | inner `elem` | agree |
| `sequences/seq-index-fail2` | 9 | index of an `int`, from `tyIndex` | agree |
| `sequences/seq-literal-fail2`, `-fail3` | 9 | literal: element not assignable | agree |
| `sequences/seq-literal-fail5` | 9 | negative key | agree |
| `sequences/seq-literal-fail6` | 9 | overlapping keys, one unkeyed | agree |
| `sequences/seq-literal-fail8` | 10 | key is no constant | agree |
| `sequences/seq-slice-fail2` | 9 | bound is no integer | agree |
| `sequences/seq-slice-fail4` | 9 | capacity | agree |
| `sequences/seq-update-fail1`, `-fail2`, `-fail3` | 9 | update | agree |
| `sequences/seq-range-fail1` | 9 | range | agree |
| `sets/set-cardinality-fail1` | 9 | `len(int)`, from `tyLen` | agree |

From `R/features/interfaces/`, with the abstraction lane at `1d663c5`:

| File | Annotated | Rule that reports it | Result |
|---|---|---|---|
| `embeddedInterfaces-fail1` | 21 | `implements`: member missing | agree |
| `embeddedInterfaces-fail2` | 27, 31 | termination of the implementation | agree |
| `embeddedInterfaces-fail3` | 23 | `implements`: `pure` differs | agree |
| `embeddedInterfaces-fail4` | 29 | assignment: member missing | agree |
| `embeddedInterfaces-fail5` | 7 | member twice through two embeddings | agree |
| `embeddedInterfaces-fail6` | 8 | recursive interface | agree |
| `embeddedInterfaces-fail7` | 11, 13 | redeclared methods, at the start of the contract | agree |
| `ghostnessOfImplementation-fail1` | 37, 39, 41, 43 | `implements`: `ghost` differs | agree |

39 files: 38 agree, one is undecided, none disagrees. These files are small and each has one error, and they were chosen by
the lane whose rules they test, so they say little about false errors. The correct files that T2, T23 and
T28 name are the better test of that.

## Rules that agree

Read against upstream without a difference other than those above: Boolean and string literals, floats,
`!`, `&&`, `||`, `+ - * / %` with the permission case, bounds of both operands and the result,
`&, |, ^, &^` and `^x` on `integer`, both shifts, `=` and the operators with their positions, cyclic constants,
`iota`, array lengths, `make`, conversions with the bounds of the operand, keyed and unkeyed
struct literals, keys of array and slice literals.

Refused where upstream has an answer, which is allowed: sums of strings of a named type, floats of a named
type, a shift in a place that wants no integer, constant division by zero (upstream crashes).

Fixes in `19f877c`: F28 (`_, _ = 1` is now an error) and F30 (`plainNames`) do what the findings asked.
F27 and F29 are not about typing and were not checked again.

For the integrator, not a typing matter: `tySelection` records a promoted *field* without the
embedded fields that lead to it (`raw_ty_struct.go:234`), while a method has them in `promoted`. The
lowering must not read `x.f` as a field of `x` itself.
