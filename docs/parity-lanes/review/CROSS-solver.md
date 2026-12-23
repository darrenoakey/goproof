# Cross reviews by the solver lane

From reading only: nothing was compiled or run, so each program below is a prediction.

| | Severity | Where | State |
|---|---|---|---|
| S1 | medium: the program dies of a stack overflow; no wrong verdict | `feMadeOf`, `absComparableType`: a circle through an anonymous struct | open |
| S2 | low: a check of the survey never sees a method | `survey_compare.go`, `provedOver` | fixed, `0b4b745` on `lane/inventory`; older than the range |
| S3 | low: the line of an error, if an assignment is written over several lines | `raw_coll_lower.go`, `collUpdateValue` | open |
| S4 | low, not reachable yet: where nothing at all is held, no error but a refusal | `raw_coll_convert.go` | open |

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
