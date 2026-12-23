# Cross reviews by the solver lane

From reading only: nothing was compiled or run, so each program below is a prediction.

| | Severity | Where | State |
|---|---|---|---|
| S1 | medium: the program dies of a stack overflow; no wrong verdict | `feMadeOf`, `absComparableType`: a circle through an anonymous struct | open |
| S2 | low: a check of the survey never sees a method | `survey_compare.go`, `provedOver` | fixed, `0b4b745` on `lane/inventory`; older than the range |
| S3 | low: the line of an error, if an assignment is written over several lines | `raw_coll_lower.go`, `collUpdateValue` | open |
| S4 | low, not reachable yet: where nothing at all is held, no error but a refusal | `raw_coll_convert.go` | open |
| S5 | **false proof**: a file with a type error is accepted | `raw_fe_walk.go`, `method`, since `d29bcc0` (V4) | fixed in `dec1727`, read |
| S6 | **false proof**, once `1b76092` and `raw_th_arith.go` are in one tree | `raw_th_arith.go`, `thArithmetic` (solver lane) | fixed in `54a265a` |
| S7 | low: a false type error, legal in Gobra and not in Go | `raw_fe_walk.go`, `method`: a method with the receiver `*B`, for `**B` | open, older than the range |
| S8 | low: a false type error, legal in Gobra and not in Go | `raw_abs_interface.go`, `absEmbeds`: `type P *S` with an embedded interface in `S` | open, older than the range |

## 1. lane/frontend, `9b903ac..be3feeb`

Read: the lane's own eight commits, with every function that they call or that asks for a method's name.

### S1. A circle through an anonymous struct

`raw_fe_recursive.go`, `feMadeOf` stops at every struct. Its comment gives the reason: `absComparableType` does not go into
a struct with a ghost field, and a field of a mathematical type that is not ghost is a type error. That is so in
actual code. Inside a ghost type declaration an ordinary struct may have such a field without the word `ghost`: the
error asks for `!isEnclosingGhost(f)` (`GhostWellDef.scala`, `typeGhostSeparation`; here `typeRule`, `s.within`).

    package p

    ghost type S seq[struct{ parts S }]

    func f(i interface{}) {
        assert typeOf(i) == type[S]
    }

The declaration is not refused: `feHolds` ends at `seq`, `feMadeOf` at the struct, and `finite` finds no circle by the text.
`typeTerm` then asks `absComparableType(S)`: `seq`, the struct, for which `absHead` says ok since it is no ghost struct and
no field is ghost, then `S` again, without end. A value of `S` that becomes an interface takes the same way. The
whole run dies, which the survey counts as crashed.

*Fix:* let `feMadeOf` go through a struct for which `absHead` gives parts: not a `ghost struct`, no field ghost or embedded. `Log`,
`History` and `Forest` of `recursive_types_legal.gobra` stay accepted. Or give `absComparableType` a set of the
declarations on its way, as `absKeepsIdentity` has; then nothing has to be refused.

### S2. The survey does not look at methods for a false proof

`provedOver` skips a function unless the line of its declaration contains its name. The name of a method in the report has the
receiver, now `(*T).m` and before `T.m`, and no line `func (t *T) m()` contains either.

    package p

    type T struct{ x int }

    func (t *T) m() {
        //:: ExpectedOutput(assert_error:assertion_error)
        assert false
    }

    func g(n int) {
        //:: ExpectedOutput(assert_error:assertion_error)
        assert n == 0
    }

If native proved `m` and refuted `g`, the file would be a disagreement, but not marked as a false proof. A run that
proves the whole file is still marked, by its exit status. *Fix:* compare with what follows the last dot of the name.

### What was asked, and holds

**T70, names of methods.**
- Every place that makes or looks up the name of a function on the shared path calls `functionName`: calls, pure calls, `go`,
  predicates, the proofs for interfaces and what they depend on, the loader, and `needed` for imports. None builds one by hand. The
  prover compares whole names. The older loaders make names of their own, and never in one program with these.
- *Two functions, one name.* The checker keeps methods by declaration and name and refuses a second, whatever the receiver. A
  receiver through an alias has the alias in its name, which nothing else can have. If two packages share a clause, equal names are
  still refused by `lowerInto` and `needed`; names that are now different belong to different functions, and each call names its own.
- *Cycles.* `reaches` and the test for recursion compare declarations, not names. The prover's cycles use the same names as
  `Dependencies`.
- *The report* cuts at the first dot, so package and function come out as `p` and `(*T).m`. A clause has no dot. I found no test and
  no pinned expectation that names a method of the shared path in the old way.

**T65, function literals.**
- The rule is upstream's: each parameter and result that is not ghost and not in ghost code needs an actual type.
- A literal in ghost code goes the old way. A use of its name asks `signatureHolds`, which knows it as ghost.
- The rule runs once for each signature, so a use of the name gives no second error.
- *Upstream files.* Of all function literals and nested functions in the corpus, four have a parameter of a ghost type, in
  `closures-calldesc2` and `closures-calldesc4-map`, and all four say `ghost`. None gets an error.

**P21, types made of themselves.**
- A circle through `seq`, `set`, `mset`, `option`, `dict` and arrays is found when its last declaration is read, also through
  several names, aliases and both sides of a `dict`. Imports have no circles, so every circle is within one package, where the same
  code runs.
- Circles through a pointer, slice, map, channel, function or interface are not refused, and need not be.
- A struct or an ADT with a sequence of itself is accepted, as it must be.
- *Other walks.* I looked at each function over types that can reach itself. `tyKnown`, `tyGhostMembers`, `tyTwice`, `absKeepsIdentity`,
  `absEmbeds` and `feComparableIn` remember where they were. `feSame`, `feAssignable`, `feMergeType`, `absTypeKey` and
  `typeTerm` stop at a name. `tyLeaves`, `tyBuilt`, `tySizeZero`, `tyOpenPointers`, `tyUnlike` and the heap's walks go through structs and arrays only,
  where `feHolds` has excluded circles. `collSort` and `thPlain` stop at a struct and an ADT. That leaves `absComparableType`, S1.

**CLEARED at `be3feeb`.** S1 should be fixed soon, but it gives no verdict at all, and the range makes nothing worse.

## 2. lane/collections, `515190c..cfc91c2`

Read: the lane's own six commits in `raw_coll_*` and `docs/parity-lanes/collections`, and what they call. The known fault of
`collSliceToSeq` is left out.

### S3. The line of a failed index

The checks of an update are recorded at the index. Gobra reports the assignment (`AssignmentError(info)`, whose position is
that of the statement), so the lines differ if the index is on another one.

    package p

    requires len(xs) == 3
    func f(ghost xs seq[int]) {
        //:: ExpectedOutput(assignment_error:seq_index_exceeds_length_error)
        ghost xs[
            3] = 1
    }

The id is right, and the line is 7 and not 6, which the survey counts as an unexpected error. No upstream file writes an assignment to
an element that way. The same holds for every index that a collection handler reads. *Fix:* give `defined` the position of the statement or
clause that is evaluated, for all lanes at once.

### S4. No permission at all

`collArrayToSeq` and `collSeqPosition` stop the run when no chunk can hold the cell (`Read` gives `ok == false`), and again when
the check comes back false. Both are the case of a permission that is certainly missing.

    package p

    func foo(p *[4]int) {
        //:: ExpectedOutput(load_error:permission_error)
        assert len(seq(*p)) == 4
    }

This is `features/arrays/array-convert-fail7.gobra`. With an empty store the function would be refused, so it stays undecided and the point
that V2 gives the right id is lost with it. Nothing calls the two functions yet, and `collConvertTerm` refuses the conversion of an
array earlier. *Fix:* where `Read` gives false, record the check with its goal, and after a failed check return a
value instead of stopping, as `collIndexValue` does since F36.

### What was asked, and holds

**`e[i] = v`, `raw_coll_assign.go`.**
- *Evaluated twice.* `e` and `i` are pure values read in one state, so reading them twice gives the same. A call or an allocation in
  `e[i]` is refused before (`raw_flow_rewrite.go`, `assignment`), and one in `v` has run by then and has a name.
- *`e[i] += v`* is `e[i] = e[i] + v`, as `Desugar.scala` has it. For a dictionary the read needs the key, with
  `map_key_not_contained`; the update alone needs nothing. Both as upstream.
- *Checks.* The assignment is the update, so `0 <= i` and then `i < len(e)` are recorded under `assignment_error`.
- *`e` in memory.* The new statement assigns to `e` itself, so a field, an element of a slice or a variable with `@` goes to the
  heap lane, which demands the write, and an element of another sequence comes back here. A place without a handler refuses.
- *Loop heads.* `loopWrites` sees the statement as written, and `assignedVariable` goes from `e[i]` to the variable of `e`, also through
  several levels, structs and arrays. Behind a pointer or in a slice the stores answer for it.
- *Types.* The update has the type of `e`, the sum that of the element, and the literal 1 of `++` is untyped. An element that is not an
  `int` refuses for `+=`. A converted value has a name with a type; an inner conversion may use that name again, since the outer
  value was read by then.

**`old`.** The handler is the core's `old`: the stores are those of the entry, so a value from memory is the old one. A parameter that was
assigned to refuses, also one of a collection type, whose terms are compared.

**T66.** Upstream gives a lookup in a map or dictionary the type `InternalSingleMulti` (`ExprTyping.scala:805-809`), and `seq(..)` and `get(..)` match
the type itself. A lookup that was given to a variable first is accepted. No upstream file has `seq` or `get` of a lookup, so none gets a
new error.

**V2, `heapCheck` instead of `r.defined`.**
- *The id* is right: both conversions replace the error of the failed function precondition by
  `LoadError(..) dueTo InsufficientPermissionError(..)`, whatever the statement (`SliceEncoding.scala:131-139`, `ArrayEncoding.scala:225-237`).
- *The empty site.* `r.defined` stops there because the id is not known. Here it is known, so recording it is right.
- *Guards.* Both functions end in `r.check` with the same state. What is known in a branch, behind `&&` or in the body of a quantifier is in
  the state, so nothing is demanded without its guard.
- *`refute`.* `r.check` stops the run for any reason other than that of the assertion or `assert_error`. So a failed conversion cannot
  count as a success. Before V2 it could, in an assertion. The price: a `refute` with a conversion whose permission is not
  evident stays undecided.
- *Contracts.* `demandsOnly` drops the points of a callee's `requires` by the site of a contract, so those with `load_error` now stay at
  the call. They follow from the permission that the same `requires` has just demanded, and if that is missing, its own error comes first.
  Points from `ensures` and from pure functions are dropped as before.
- A goal that is nil would be skipped by `heapCheck` without a word. `sliceReadable` can give nil, and `collSliceToSeq` refuses first.
  `Read` never gives nil.

**CLEARED at `cfc91c2`.**

## 3. lane/frontend, `be3feeb..d29bcc0`

Read: the lane's five commits, every caller of `feScalar`, `constInt`, `constInCode` and `feConstOf` in the source, and every caller of
`method` and `member`.

### S5. A pointer to a pointer has the promoted methods

Before V4, `method` took one pointer off and gave nothing unless a named type was left. Now it asks the `Member` hook for whatever is left. For
`**S` that is `*S`, and `tyStep` in the hook takes off a second pointer.

    package p

    type I interface {
        m() (r int)
    }

    type B struct{}

    func (b B) m() (r int) {
        return 1
    }

    type S struct {
        B
    }

    func f(pp **S) {
        //:: ExpectedOutput(type_error)
        var i I = pp
    }

Upstream follows one pointer only: `case PointerT(t) if !pastDeref` (`MemberResolution.scala`, `pastPromotions`), so `**S` has no
members and does not implement `I`. Go says the same. Here `absMemberOf` finds `B.m`, `**S` implements `I`, the proof is made for `B`, and
`f` is proved. A call `pp.m()` is refused elsewhere, so only the conversion shows it. No upstream file does this.

*Fix,* in `method`, after `t = t.Elem`: `if feBad(t) || feIsPointer(t) { return nil, nil }`. A control: `var i I = pp` is an error, also for a
struct type without a name behind the two pointers. Older and not from this range: with `type P *S`, a `*P` goes the same way
through `tyStep`. Taking off at most one pointer in total, there, closes both.

### S6. Products still fold bit operations

`1b76092` has `value` ask `constInCode`, but `thArithmetic` in `raw_th_arith.go`, which this branch does not have, asks `c.constInt`.

    package p

    func f() {
        //:: ExpectedOutput(assert_error:assertion_error)
        assert (1 | 2) * 1 == 3
    }

In the merged tree the product is a constant expression and becomes 3, so the assertion is proved. For Gobra `1 | 2` is a function without a
body. *Fix:* `feConstOf(r, x)`, which is right before and after the merge. The file is mine; I fix it on `lane/solver`. It should be merged
together with `1b76092`.

### What was asked, and holds in `1b76092`

- *The list in LOWERING.md is complete.* `feScalar` has 29 uses in 13 files at that commit, and each is in a row of the table. Four of them ask
  for `"bool"` only. Newer files in `native-parity-next` add five: two ask for `"bool"`, `raw_coll_assign.go` allows `+=` for any integer now,
  which is right, and two are in `raw_th_arith.go`. That file has its keys for `int` and `integer` only, so a product of two unknowns
  of a sized type is refused. That is incomplete, not wrong.
- *One type in Gobra.* `IntEncoding.typ` and all its operations match any `IntT`. A conversion between integer types is its operand
  (`TypeEncoding.scala:253`). Nothing states a bound.
- *Quantifiers.* A bound `uint8` has no range, as upstream: `forall i uint8 :: i <= 255` is not proved. The solver's premise from the
  type is empty for it.
- *Division.* Quotients by a number truncate, for negative operands too. `raw_fe_constant.go` folds with `Quo` and `Rem`, as Scala's `BigInt`.
- *Constants.* One outside its type is a type error: in a declaration, an assignment and a conversion (`tyConversion`). `^x` of an
  unsigned type is taken modulo its size, as `ConstantEvaluation.scala:94-106`. For a named type there is no value in either. Shifts where Gobra
  and Go differ are refused. A name has the value of its declaration also in code, which Gobra computes there.
- *Bit operations in code.* `constInCode` gives nothing as soon as one of them occurs, also below a conversion or a sum. The expression
  then goes to `value`, which refuses it. As a key of a literal or a length of `make` it is refused, never read as another number.
  In an amount it is not known to be positive.
- *Interfaces.* The functions into and out of an interface go by `absTypeKey`, so `int8` and `int` stay apart, `rune` is `int32` and `byte` is `uint8`,
  as in `TypeComponentImpl.scala:59-65`. A value of a sized type gets there with its static type, since `feSameForm` is false between an
  integer and an interface. A constant without a type is refused.
- *Measures.* The order is that of `Int` with a bound that has to be shown. For an unsigned type that is `0 <= n`, which nothing gives, as
  upstream.
- *Memory.* Cells of all integer types have the sort `Int`. No fact is drawn from two integer types being different.

Not read: whether the older loaders, which run first, fold bit operations in code.

**`1b76092`: CLEARED, to be merged with the fix of S6.**
**BLOCKED at `d29bcc0` by S5.**

## 4. lane/types, `cf17a00..fa9d4ab`

Read: V1, V3 and T73 with their controls, `tyChains`, `tyMember`, `tySelect`, `absMemberOf` and `uniqueLocals`; of FALSE_ERRORS.md the findings only.

**No finding.** What was asked:

**V3: can the wrong method be taken now?** No.
- `union` keeps the member of the lower rank, and only `promote` and `promoteItf` raise a rank, by one
  (`AdvancedMemberSet.scala`). `tyChains` gives the shortest chains, one field for each `promote`, and the path of a promoted method is such a
  chain too. So the two lengths are the two ranks, or less than the rank for a member that an interface embeds.
- The method counts only if its path is strictly shorter, and then it has the lower rank for certain. With equal lengths, or without a
  promoted method, the refusal stays.
- Methods with a ghost pointer as receiver are left out of the path, as upstream leaves them out of the set, so a deeper method behind one is
  the right one. An embedded predicate of the same name is compared by the same rule, and is in the same set upstream.
- `absMemberOf` still has the old rule until request 23 is taken. It only refuses more.

**V1: the position.** Upstream gives the `exists` the position of the condition, and its parser drops the parentheses around it
(`AssertionEncoding.scala`, `AssignSuchThat`; `ParseTreeTranslator.scala:1120`). `feUnparen(cond).Pos()` is that place, also if the condition starts with a parenthesis that
belongs to its left operand. Every failure inside the assertion gets the one id there, so moving those points to it is right. Points with another
site keep their own.

**T73: string constants.**
- *Itself.* A constant that reaches itself is a type error (`cycle`) and has no type, so `constantNamed` does not follow it. `constString` follows
  no name at all, so nothing can go round.
- *Another constant.* `const b = a` for strings is a type error upstream, since `stringConstantEval` has no case for a name. `constString` has none
  either, so it stays one, and only one step is taken from a use.
- *Another package.* `p.C` is read as the name in its own package, and its declaration gives the value. One that repeats the expression of the line
  above has no value for the importer, because `implicit` belongs to the file that declares it. That ends in a refusal.
- *Typed.* `const n Name = "x"` has the bytes of its expression and keeps its type, also as an interface value.
- *Hidden.* The entity decides, not the text: a parameter or variable of that name is no constant, and it has a name of its own by then.
- *Not folded in code.* `"a" + "b"` and `c + "b"` are sums there, of which only the length is known.
- It needs `constant:KIND` of `1b76092`. Without it a named string constant is refused, as before.

Finding E1 of FALSE_ERRORS.md is right: `thConstructors` and `thDomainFunctions` give a false type error if a constructor shares its name with
another declaration. The two callers are mine; the table that they need is the front end's.

**CLEARED at `fa9d4ab`.**

## 5. lane/frontend, `d29bcc0` and `dec1727` together

Read: both changes to `method` with their controls, every caller of `method`, `member`, `tyStep`, `tyChains`, `tyMember` and `tyLookup`, and
`MemberResolution.scala:140-300`, `Implements.scala:55-75`, `UnderlyingType.scala`.

**At most one pointer in total.** `method` takes one off where the type itself is a pointer, and `tyStep` in the hook one more. `method` now stops
between the two if what is left is a pointer under its names. `go(pastDeref)` in `pastPromotions` does the same.

| Type | Upstream | Here |
|---|---|---|
| `*S`, `*struct{ B }` | promoted | `method` takes the pointer off, the hook none |
| `P` with `type P *S` | promoted, not the methods of `S` itself | `method` takes none, the hook one |
| `**S`, `*P`, `**struct{ B }` | nothing promoted | stops in `method` |
| `gpointer[S]`, and `*` and `gpointer` mixed | as `*`: the pattern `PointerT` matches both (`Type.scala:81-91`) | `feIsPointer` is both |
| `*P` with a method declared on `P` | has it | found before the stop, as `impl-shorthand-simple01.gobra` needs for `P` |
| an embedded `*A`, or `P` with `type P *A` | followed, each embedded field starts anew | `tyStep` for each field takes one |
| an embedded `*P` | not followed | `tyStep` ends at a pointer |

*Around it.* Fields go through `tyStep` or `fieldOf` alone, which take one. `tyInsideBefore` starts from the type itself, so one too. `tySelect` calls `tyMember`
after it has taken one off, but only to choose between a refusal and an error, and only if a method was found that the type does not have.

**No legal selection or conversion gets a new type error.** The new stop is reached only for a pointer to a pointer. Before `d29bcc0` such a type
had no promoted methods either. The corpus has one such type, in `issues/000034-2.gobra`, which is a parser error.

### S7. The methods of `*B` for a `**B`

Older than this range, found while comparing.

    package p

    type I interface {
        k()
    }

    type B struct{}

    func (b *B) k() {}

    func f(pp **B) {
        var i I = pp
    }

Gobra gives a pointer type the methods of its own type and of what it points to:
`case pt@ PointerT(st) => receiverSet(pt) union receiverSet(st).ref` (`MemberResolution.scala:271-277`). For `**B` the second is `*B`, so `k` is there and the
conversion has no error, although Go has one. Here `method` looks for methods only if a named type is left, and `missing` reports. *Fix:* refuse a pointer to a pointer to
a named type that has a method of this name with a `*` receiver. No upstream file has it.

### S8. An interface embedded behind a named pointer type

    package p

    type I interface {
        m()
    }

    type S struct {
        I
    }

    type P *S

    func f(p P) {
        var i I = p
    }

`pastPromotions` follows `P` to `S` and has `m` from the interface. Here `c.method` leaves such members out, and `absEmbeds`, which should refuse, takes a pointer off
only if the type is written as one, so it sees no struct in `P` and the conversion is reported as an error. *Fix:* use `tyStep` there. The file is the
abstraction lane's. No upstream file has it.

**CLEARED at `dec1727`.** That includes `d29bcc0`.
