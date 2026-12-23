# Collections: the ground files and what each sends to the solver

Lane `collections`. Status: written, not compiled, not run (hold in force).
Read against `native-parity-next` from `1532a93` (sequences, sets, multisets,
options and dictionaries reviewed and merged into `solver/smt`).

The 116 ground files are the positive and negative files of the corpus that
use no quantifier, `old`, permission or `match`. For each: the collection
terms `raw_coll_lower.go` sends, and where `solver/smt` defines them.

## Every builder method the lowering calls exists

52 names, checked by signature against `solver/logic` at this merge:
`SeqLit SeqRange SeqLen SeqAt SeqConcat SeqTake SeqDrop SeqUpdate SeqHas
SeqToSet SeqToBag SetLit SetRange SetUnion SetInter SetMinus SetSubset
SetHas SetCard BagLit BagUnion BagInter BagMinus BagSubset BagCount BagCard
BagToSet SetToBag None Some IsSome Get Ite Eq Not Le Lt Sub Int BoolSort
IntSort RatSort Opaque SeqOf SetOf MultisetOf OptionOf DictOf DictEmpty
DictPut DictKeys DictGet Fresh`. Every call has a valid arity. A badly sorted
call does not crash: `solver/logic` records it and `Err()` reports it; the
bridge (`raw_jump_terms.go:137`) turns that into undecided, and
`collValue` now stops at the expression that caused it.

## What `smt.Check` defines, by where

| Terms | Where in `solver/smt` |
|---|---|
| literals, ranges, union, intersection, difference; bag counts add, take the minimum, subtract to zero | `define.go`, by sort |
| membership `SeqHas`, `SetHas`, `BagCount` | `define.go`, `demand.go:274` |
| subset of sets and bags | `demand.go:42,352` |
| `SeqConcat`, `SeqTake`, `SeqDrop`, `SeqUpdate` | `define.go:145-152`, `demand.go:187-193` |
| lengths `SeqLen`, `SetCard`, `BagCard` | `define.go:68,78`; defined per operation, checked against the elements present; only regions of several unknown sets are beyond it |
| options: `IsSome(o) <==> o != none`, `IsSome(o) ==> o == some(get(o))` | `define.go:110-119` |
| `SeqAt`, `Get`, `DictGet` of an absent key | an unspecified value in a model; `model.go:213` |
| dictionary keys as the set of the `DictPut` chain; a lookup of a stored key | `define.go:78-99,121-131` |

`IsSome` and `DictKeys` have no `Op` of their own in the solver; they are
handled structurally for every registered option or dictionary term.

## The files

Made from the token inventory (`ops.py`), which is coarse: `=` and `At/Get`
also match integer equality and Go map indexing, so a file's list can name
more than it sends. The column says what could be sent, never less.

| File | Class | Collection terms sent | Coverage in smt.Check |
|---|---|---|---|
| `maps/maps-declared-type-simple1` | negative | =, At/Get + defined | Eq; define; unspecified in model |
| `maps/maps-nested` | positive | DictPut, Has/Count, =, At/Get + defined | Eq; define 121-131; define+demand; define; unspecified in model |
| `maps/math-maps-declared-type-simple1` | negative | DictPut, =, At/Get + defined | Eq; define 121-131; define; unspecified in model |
| `maps/math-maps-fail1` | negative | =, At/Get + defined, Len/Card, ¬= | **sizes: listed facts only**; Eq; define; unspecified in model |
| `maps/math-maps-simple2` | positive | DictPut, Has/Count, =, At/Get + defined, range→not lane | Eq; define 121-131; define+demand; define; unspecified in model; — |
| `multisets/multiset-cardinality-fail3` | negative | =, Len/Card, BagLit, Union | **sizes: listed facts only**; Eq; define |
| `multisets/multiset-cardinality-fail4` | negative | =, Len/Card, Subset | **sizes: listed facts only**; Eq; demand 42,352 |
| `multisets/multiset-cardinality-simple1` | positive | =, Len/Card, BagLit, ¬=, SetLit, Union | **sizes: listed facts only**; Eq; define |
| `multisets/multiset-contains-fail4` | negative | Has/Count, = | Eq; define+demand |
| `multisets/multiset-contains-fail5` | negative | Has/Count, BagLit | define; define+demand |
| `multisets/multiset-contains-simple1` | positive | Has/Count, =, Inter, BagLit, Subset, Union | Eq; define; define+demand; demand 42,352 |
| `multisets/multiset-convert-fail10` | negative | Has/Count, BagCount | define+demand; demand counts |
| `multisets/multiset-convert-fail11` | negative | Has/Count, SeqLit | define; define+demand |
| `multisets/multiset-convert-fail5` | negative | Has/Count, BagLit | define; define+demand |
| `multisets/multiset-convert-fail6` | negative | Has/Count, ¬= | Eq; define+demand |
| `multisets/multiset-convert-fail9` | negative | none: integers and Booleans only | — |
| `multisets/multiset-convert-simple1` | positive | Has/Count, =, Inter, BagLit, Minus, Union | Eq; define; define+demand |
| `multisets/multiset-convert-simple2` | positive | Has/Count, =, At/Get + defined, Inter, Len/Card, BagLit, BagCount, SeqLit, Minus, Subset, Union | **sizes: listed facts only**; Eq; define; define+demand; define; unspecified in model; demand 42,352; demand counts |
| `multisets/multiset-convert-simple3` | positive | Has/Count, = | Eq; define+demand |
| `multisets/multiset-declared-type-simple1` | negative | Has/Count, BagLit | define; define+demand |
| `multisets/multiset-intersection-fail3` | negative | =, Inter, BagLit, ¬= | Eq; define |
| `multisets/multiset-intersection-fail4` | negative | =, Inter, BagLit | Eq; define |
| `multisets/multiset-intersection-simple1` | positive | =, Inter, BagLit, Union | Eq; define |
| `multisets/multiset-literal-fail10` | negative | =, BagLit | Eq; define |
| `multisets/multiset-literal-fail13` | negative | =, BagLit | Eq; define |
| `multisets/multiset-literal-fail5` | negative | =, BagLit | Eq; define |
| `multisets/multiset-literal-simple1` | positive | =, BagLit | Eq; define |
| `multisets/multiset-literal-simple2` | positive | =, BagLit, BagCount | Eq; define; demand counts |
| `multisets/multiset-multiplicity-fail4` | negative | =, BagCount | Eq; demand counts |
| `multisets/multiset-multiplicity-simple1` | positive | =, Inter, BagLit, BagCount, Union | Eq; define; demand counts |
| `multisets/multiset-range-fail3` | negative | Has/Count | define+demand |
| `multisets/multiset-range-simple1` | positive | Has/Count, =, Len/Card, BagLit, SeqLit, SeqRange, Union | **sizes: listed facts only**; Eq; define; define+demand |
| `multisets/multiset-setminus-fail3` | negative | =, BagLit, ¬=, Minus | Eq; define |
| `multisets/multiset-setminus-fail4` | negative | =, BagLit, Minus | Eq; define |
| `multisets/multiset-setminus-simple1` | positive | =, BagLit, Minus | Eq; define |
| `multisets/multiset-subset-fail3` | negative | BagLit, Subset | define; demand 42,352 |
| `multisets/multiset-subset-fail4` | negative | =, Subset | Eq; demand 42,352 |
| `multisets/multiset-subset-simple1` | positive | =, Inter, BagLit, Subset, Union | Eq; define; demand 42,352 |
| `multisets/multiset-type-simple1` | positive | none: integers and Booleans only | — |
| `multisets/multiset-type-simple2` | positive | none: integers and Booleans only | — |
| `multisets/multiset-union-fail3` | negative | =, BagLit, ¬=, Union | Eq; define |
| `multisets/multiset-union-fail4` | negative | =, BagLit, Union | Eq; define |
| `multisets/multiset-union-simple1` | positive | =, BagLit, ¬=, Union | Eq; define |
| `options/options-fail4` | negative | =, Get, Some | Eq; define 110-119; define 113-118 |
| `options/options-fail5` | negative | =, None, SeqLit, Some | Eq; define; define 110-119 |
| `options/options-fail6` | negative | =, Get, None, Some | Eq; define 110-119; define 113-118 |
| `options/options-simple2` | positive | Has/Count, =, Get, Len/Card, BagCount, ¬=, None, SeqLit, Some | **sizes: listed facts only**; Eq; define; define 110-119; define 113-118; define+demand; demand counts |
| `options/options-simple3` | positive | =, Get, BagLit, ¬=, None, SetLit, Some | Eq; define; define 110-119; define 113-118 |
| `sequences/seq-append-simple1` | positive | =, SeqLit | Eq; define |
| `sequences/seq-contains-fail4` | negative | Has/Count | define+demand |
| `sequences/seq-contains-simple1` | positive | Has/Count, =, ¬=, SeqLit, SeqRange | Eq; define; define+demand |
| `sequences/seq-convert-fail2` | negative | =, SeqLit | Eq; define |
| `sequences/seq-convert-simple1` | positive | =, Len/Card, SeqLit | **sizes: listed facts only**; Eq; define |
| `sequences/seq-declared-type-simple1` | negative | =, At/Get + defined, SeqLit | Eq; define; define; unspecified in model |
| `sequences/seq-index-fail10` | negative | At/Get + defined, Len/Card | **sizes: listed facts only**; define; unspecified in model |
| `sequences/seq-index-fail4` | negative | At/Get + defined, Len/Card | **sizes: listed facts only**; define; unspecified in model |
| `sequences/seq-index-fail5` | negative | =, At/Get + defined, Len/Card | **sizes: listed facts only**; Eq; define; unspecified in model |
| `sequences/seq-index-fail7` | negative | At/Get + defined, Len/Card | **sizes: listed facts only**; define; unspecified in model |
| `sequences/seq-index-fail8` | negative | At/Get + defined, Len/Card | **sizes: listed facts only**; define; unspecified in model |
| `sequences/seq-index-fail9` | negative | At/Get + defined, Len/Card | **sizes: listed facts only**; define; unspecified in model |
| `sequences/seq-index-simple1` | positive | =, At/Get + defined, Len/Card, SeqLit, SeqRange | **sizes: listed facts only**; Eq; define; define; unspecified in model |
| `sequences/seq-index-simple2` | positive | =, At/Get + defined, Len/Card | **sizes: listed facts only**; Eq; define; unspecified in model |
| `sequences/seq-length-simple1` | positive | =, Len/Card, SeqLit | **sizes: listed facts only**; Eq; define |
| `sequences/seq-literal-fail7` | negative | =, SeqLit | Eq; define |
| `sequences/seq-literal-simple1` | positive | =, At/Get + defined, ¬=, SeqLit | Eq; define; define; unspecified in model |
| `sequences/seq-literal-simple2` | positive | =, At/Get + defined, Len/Card, SeqLit | **sizes: listed facts only**; Eq; define; define; unspecified in model |
| `sequences/seq-literal-simple3` | positive | =, SeqLit | Eq; define |
| `sequences/seq-multiplicity-fail3` | negative | BagCount | demand counts |
| `sequences/seq-multiplicity-fail4` | negative | BagCount, ¬=, SeqLit | Eq; define; demand counts |
| `sequences/seq-multiplicity-fail5` | negative | BagCount, SeqLit | define; demand counts |
| `sequences/seq-multiplicity-fail6` | negative | Has/Count, =, BagCount | Eq; define+demand; demand counts |
| `sequences/seq-multiplicity-simple1` | positive | Has/Count, =, Len/Card, BagCount, SeqLit | **sizes: listed facts only**; Eq; define; define+demand; demand counts |
| `sequences/seq-range-simple1` | positive | =, Len/Card, SeqLit, SeqRange | **sizes: listed facts only**; Eq; define |
| `sequences/seq-slice-simple1` | positive | Has/Count, =, At/Get + defined, Len/Card, SeqLit | **sizes: listed facts only**; Eq; define; define+demand; define; unspecified in model |
| `sequences/seq-type-simple1` | positive | none: integers and Booleans only | — |
| `sequences/seq-type-simple2` | positive | none: integers and Booleans only | — |
| `sequences/seq-update-fail5` | negative | At/Get + defined | define; unspecified in model |
| `sequences/seq-update-fail6` | negative | At/Get + defined | define; unspecified in model |
| `sequences/seq-update-fail8` | negative | At/Get + defined | define; unspecified in model |
| `sequences/seq-update-simple1` | positive | =, At/Get + defined, Len/Card, SeqLit | **sizes: listed facts only**; Eq; define; define; unspecified in model |
| `sets/set-cardinality-fail2` | negative | Inter, Len/Card | **sizes: listed facts only**; define |
| `sets/set-cardinality-fail3` | negative | =, Len/Card, Subset | **sizes: listed facts only**; Eq; demand 42,352 |
| `sets/set-cardinality-simple1` | positive | =, Len/Card, SeqLit, SetLit, Union | **sizes: listed facts only**; Eq; define |
| `sets/set-contains-fail3` | negative | Has/Count, SetLit | define; define+demand |
| `sets/set-contains-simple1` | positive | Has/Count, =, Inter, SetLit, Subset, Union | Eq; define; define+demand; demand 42,352 |
| `sets/set-convert-fail10` | negative | =, Minus | Eq; define |
| `sets/set-convert-fail11` | negative | none: integers and Booleans only | — |
| `sets/set-convert-fail3` | negative | Has/Count, SetLit | define; define+demand |
| `sets/set-convert-fail7` | negative | Has/Count, =, At/Get + defined | Eq; define+demand; define; unspecified in model |
| `sets/set-convert-fail8` | negative | Has/Count | define+demand |
| `sets/set-convert-simple1` | positive | Has/Count, =, SetLit, Union | Eq; define; define+demand |
| `sets/set-convert-simple2` | positive | Has/Count, =, At/Get + defined, Inter, Len/Card, SeqLit, SeqRange, SetLit, Subset, Union | **sizes: listed facts only**; Eq; define; define+demand; define; unspecified in model; demand 42,352 |
| `sets/set-declared-type-simple1` | negative | Has/Count, SetLit | define; define+demand |
| `sets/set-disable-axioms-fail1` | negative | =, Union | Eq; define |
| `sets/set-intersection-fail4` | negative | =, Inter, SetLit | Eq; define |
| `sets/set-intersection-fail5` | negative | =, Inter, SetLit | Eq; define |
| `sets/set-intersection-simple1` | positive | =, Inter, SetLit, Union | Eq; define |
| `sets/set-literal-fail5` | negative | =, SetLit | Eq; define |
| `sets/set-literal-fail8` | negative | =, SetLit | Eq; define |
| `sets/set-literal-simple1` | positive | =, ¬=, SetLit | Eq; define |
| `sets/set-literal-simple2` | positive | =, SetLit | Eq; define |
| `sets/set-multiplicity-fail3` | negative | BagCount | demand counts |
| `sets/set-multiplicity-fail4` | negative | Has/Count, =, BagCount | Eq; define+demand; demand counts |
| `sets/set-multiplicity-fail5` | negative | BagCount, SetLit | define; demand counts |
| `sets/set-multiplicity-simple1` | positive | Has/Count, =, Inter, Len/Card, BagCount, SetLit, Minus, Subset, Union | **sizes: listed facts only**; Eq; define; define+demand; demand 42,352; demand counts |
| `sets/set-range-fail3` | negative | Has/Count | define+demand |
| `sets/set-range-simple1` | positive | Has/Count, =, Inter, Len/Card, SetLit, SetRange, Minus, Union | **sizes: listed facts only**; Eq; define; define+demand; via SeqToSet |
| `sets/set-setminus-fail4` | negative | =, SetLit, Minus | Eq; define |
| `sets/set-setminus-fail5` | negative | =, SetLit, Minus | Eq; define |
| `sets/set-setminus-simple1` | positive | =, Inter, SetLit, Minus, Union | Eq; define |
| `sets/set-subset-fail5` | negative | SetLit, Subset | define; demand 42,352 |
| `sets/set-subset-simple1` | positive | =, Inter, SetLit, Subset, Union | Eq; define; demand 42,352 |
| `sets/set-type-simple1` | positive | = | Eq |
| `sets/set-type-simple2` | positive | none: integers and Booleans only | — |
| `sets/set-union-fail4` | negative | =, SetLit, Union | Eq; define |
| `sets/set-union-fail5` | negative | =, SetLit, Union | Eq; define |

116 ground files: 88 use only terms smt.Check defines; 28 also need a collection size (API.md: sizes use listed facts only, so those can be Unknown, never wrong).


## Three files by hand through the whole path

Against `lane/frontend` `cd10231` merged, read, not run.

**A type error: `sets/set-union-fail1`** (`ghost u := s union t`, `s: seq[int]`).
`loadSharedPackage` parses and calls `feCheckFile`. `feAdmit`: every stem is
in `feCore` (`stmt::=`, `type:name`) or registered (`type:seq`, `type:set`,
`bin:union`). The walk types the children, then `rule("bin:union", "seq")`:
no `bin:union:seq`, so `bin:union`, `collUnordered`, which reports at the
left operand, line 9, the annotated line; the parent stays silent.
`c.err()` is a `*RawTypeErrors` with that one line.

**An index error: `sequences/seq-index-fail4`** (`requires 0 < len(xs)`,
`ghost n := xs[-1]`; expects `assignment_error:seq_index_negative_error`).
Typing has nothing to say: `index:seq` and `call:len:seq` are well typed. In
the executor a declaration sets `r.site = "assignment_error"` before it
evaluates its value (`raw_jump_exec.go:524`); `collIndexValue` records
`r.defined(0 <= -1, "seq_index_negative_error")`, which `0 < len(xs)` does not
carry; the path ends with that obligation at line 9, the annotated line.
The same holds for `if` (`conditional_error`, line 588) and `for`
(`for_loop_error`, line 683).

**A verified ground file: `sequences/seq-range-simple1`, example2**
(`assert seq[1..4] == seq[int]{1, 2, 3}`). Typing: `form:seq range`,
`lit:seq`, `bin:==:seq`, `stmt:assert` (core). Lowering: the range is
`SeqRange(1, 4)` as a `collValue`; the literal is `SeqLit(Int, 1, 2, 3)`;
`==` is `termBool(Eq(..))`, a `sliceBool` with a term atom; `r.check` builds a
`TermQuery` and `smt.Check` answers. By the solver's reading (`define.go`),
`SeqRange(1,4)` has length 3 with positions 1, 2, 3 and `Eq` is extensional,
so it holds. Whether it does is not known until anything runs.

## What each typing file still needs, by key

Every key registered in the tree is either the core's or this lane's; no
other lane has registered one yet. `feCore` admits the statement forms and
`==>`, `===`, `!==`, but **no ordinary Go operator**: `==`, `!=`, `&&`, `||`,
`<`, `<=`, `+`, `-` are stems `bin:==` and the like, which nothing lists. So
today `feAdmit` refuses nearly every file, in every lane. The frontend lane
writes literals, arithmetic, `&& || !` and assignment next. Once they land:

After `native-parity-next` with the frontend's literals, arithmetic and
assignment, and `lane/types`, every key the 95 need is owned:

| Of the 95 pinned typing files | Files | What reports the annotated error |
|---|---|---|
| a collection handler of this lane | 90 | `raw_coll_typing.go` |
| `m1 - m2`, `m1 + m2` on a multiset | 2 | `feArithmetic`: "... is not assignable to integer" |
| `m1 <= m2` on a multiset | 1 | `tyComparison`: "neither operand is assignable to the type of the other" |

So all 95 are candidates for a real verdict, and
`TestCollectionsTypingOnlyFilesThroughLoadGobraPackage`
(`raw_coll_load_test.go`) is written to be the first thing that runs: it
counts them and lists every refusal with its text.

A correction of an earlier claim here: `r.fail` is a method of `jumpLane`
(`raw_jump.go:91`), which `jumpRun` embeds; a search for a method of
`jumpRun` does not find it. There was no shared blocker. This lane refuses
through `unsupported`, which is the same thing.

## What this means

- 88 files send only terms that `smt.Check` defines. Whether each then holds
  or fails as annotated is not known until anything runs.
- 28 also need a collection size. Corrected by the solver lane: a sequence's
  length is fully defined for every operation, and a set's or multiset's
  size has a definition for literals, union, intersection, difference and
  conversions, and is checked against the elements present. So
  `multiset-cardinality-*`, `seq-length-*` and `seq-index-*` are meant to be
  decided both ways. The gap is general reasoning over regions of several
  unknown sets, which the corpus does not need. Sizes are not counted as
  Unknown.
- Files that use `domain(m)`, `range(m)`, `dict(goMap)`, `match` or a `range`
  statement are not lowered by this lane yet (`math-maps-simple2` names
  `range(m)`); they stay refused until there is a rule.
