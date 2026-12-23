# Collections: operations in the corpus

Lane `collections`. Status: written, nothing compiled (hold in force).
Sources: Gobra v26.09 `d2c5af5`, read from `upstream/gobra-d2c5af5/src/main`.
Nothing here says that GoProof decides any file.

- `T/` = `src/main/scala/viper/gobra/frontend/info/implementation/typing/`
- `D:` = `src/main/scala/viper/gobra/frontend/Desugar.scala`
- `E/` = `src/main/scala/viper/gobra/translator/encodings/`
- `L/` = `src/main/scala/viper/gobra/translator/library/`
- `G:` = `src/main/antlr4/GobraParser.g4` and `GobraLexer.g4`

`D:3266` is line 3266 of that file at `d2c5af5`.

## The corpus

`src/test/resources/regressions/features/{sequences,sets,multisets,maps,options}`:
261 files, classified by their `//:: ExpectedOutput(..)` annotations:

| Class | Meaning | Files | Needs |
|---|---|---|---|
| typing-only | every annotation is `type_error` | 135 | source typing only, no theory |
| parser-only | every annotation is `parser_error` | 3 | the frontend parser |
| positive | no annotation | 52 | typing, and every assertion holds |
| negative | verification ids | 71 | typing, one refusal with that id on that line |

116 of the 123 proof files use no quantifier, `old`, permission or `match`;
those are the ground obligations. Last survey (`3be3e69`): all 261 undecided. The parser-only files are
`seq-slice-fail5`, `seq-slice-fail6` and `seq-update-fail7`.

Upstream compares (line, id) only (`review/COMPARISON.md`). So a typing-only
file is decided when its annotated lines carry a `type_error` and no other
line does. Gobra's message text is listed for the checker to emit; the corpus
does not pin it.

Counts come from `tmp/lane-collections/ops.py` (kept outside this worktree,
not committed). It tokenizes each file, drops comments and strings, and
classifies each construct by the token to its left. `T/P/N` is the number of
typing-only / positive / negative files in which the construct occurs outside
comments. The inventory selects slices; it is coarse for `index` (arrays and
Go maps included) and `eq` (integer equality included).

## Rules shared by every operation

Gobra checks a node only once its children are well defined, and removes
duplicate messages at one site (`Info.scala:393`). So an ill-typed operand
gives one error, at the operand, and nothing at its parent. This ordering
decides most typing-only files.

| Rule | Where | Message |
|---|---|---|
| A collection type is a ghost type. A variable, parameter, result or field of a ghost type must be declared `ghost`. | `T/ghost/separation/GhostTyping.scala:171-174` | not this lane |
| A ghost expression cannot flow into actual code: `x := e`, `x = e`, a call argument, a `return`, an `if` or `for` condition. | `GhostAssignability.scala:44,71-86` | `ghost error: ghost cannot be assigned to non-ghost` and variants |
| `x elem s`: `ghostComparableTypes(x, s.elem)` | `T/ghost/GhostExprTyping.scala:165-173` | `X is not comparable in ghost with Y` |
| `x # m`: `comparableTypes(x, m.elem)`. An actual value may be counted in a ghost collection. | `GhostExprTyping.scala:174-180` | `X is not comparable with Y` |
| Literal elements: `assignableTo(elem)` | composite literal typing | not this lane |
| `++`, `union`, `intersection`, `setminus`: `mergeableTypes(l, r)`, which is identity after reducing named types, with untyped-integer rules | `T/property/TypeMerging.scala:17-58` | `X is not mergeable with Y` |
| `==`, `!=` on ghost types: `ghostComparableTypes(l, r)` | `GhostExprTyping.scala:137-146` | `X is not comparable in ghost with Y` |
| `len(seq\|set\|mset\|dict)` also needs `isPureExpr(op)` | `T/ExprTyping.scala:586-597` | `expected pure expression without permissions, but got E` |

Ghostness of declarations and statements, Go `map` typing (comparable key,
`make`, `&m[k]`), `cap`, struct fields, parameter and result lists, and call
argument typing are not this lane's rules. Each is marked where a corpus file
needs it.

## Types

| Type | Grammar | Gobra type | Encoding |
|---|---|---|---|
| `seq[T]` | `G:183 sqType` | `SequenceT(T)` | Viper `Seq[T]` |
| `set[T]` | same | `SetT(T)` | Viper `Set[T]` |
| `mset[T]` | keyword `mset` | `MultisetT(T)` | Viper `Multiset[T]` |
| `dict[K]V` | `G:500` | `MathMapT(K, V)` | Viper `Map[K]V` |
| `option[T]` | `G:183` | `OptionT(T)` | domain `Option[T]`: `optSome`, `optNone`, `optGet`, `optIsNone` |

Each is well defined exactly when its argument types are
(`T/ghost/GhostTypeTyping.scala:17-30`). Nesting is unrestricted
(`seq[seq[seq[int]]]`, `set[set[set[bool]]]`, `mset[mset[mset[bool]]]`,
`option[option[option[bool]]]`, `dict[int](dict[int]int)`). A named struct
element type occurs (`seq[Point]`, `set[Point]`, `mset[Point]`, `cell`,
`*cell`).

`SetT`, `MultisetT` and `MathMapT` share the trait
`GhostUnorderedCollectionType`; `SequenceT` does not. This is what separates
the `union` family from `++`.

No corpus file uses a named type whose underlying type equals that of
another named type as an element, so this lane reduces named element types
eagerly and refuses a file where two such named types meet.

## Literals

| Construct | Typing | Meaning | T/P/N | Obligation |
|---|---|---|---|---|
| `seq[T]{a, b, c}` | every element `assignableTo(T)` | `Seq(a, b, c)` | 12/17/7 | none |
| `seq[T]{k: v, ...}` | every element keyed or none; each key a constant integer `>= 0`; keys distinct; length is `1 + max key`; a position without an element holds `dflt(T)` (`D:3266-3274`) | chunks of `Seq(..)` joined by `++` with `emptySequence(n)` between (`E/sequences/SequenceEncoding.scala`, `chunkify`) | | none |
| `set[T]{a, b}` | elements `assignableTo(T)`; no keys | `ExplicitSet`; `{}` is `EmptySet` | 12/15/13 | none |
| `mset[T]{a, b, a}` | elements `assignableTo(T)`; no keys | `ExplicitMultiset`; `{}` is `EmptyMultiset` | 15/13/14 | none |
| `dict[K]V{k1: v1, ...}` | keys to `K`, values to `V` | `ExplicitMap`, behind an assertion that the key set has the key sequence's length | 0/2/1 | holds iff the keys are distinct, else `assert_error:repeated_map_key_reason` |

Typing-only files: `seq-literal-fail2,3` (element not assignable), `-fail5`
(negative key), `-fail6` (`1:42, 12`: key 1 overlaps), `-fail8`
(non-constant key); `set-literal-fail2,3`; `set-literal-fail7` and
`multiset-literal-fail12` (keys not allowed); `multiset-literal-fail9` and
`-fail11` (element types). No corpus file mixes keyed and unkeyed elements
without overlap; this lane refuses such a literal rather than accept it by
silence.

The default value of a `seq`, `set` or `mset` result variable is empty
(`multiset-literal-simple1` example4), so a function's result of a collection
type starts as the empty collection.

## Range

`seq[a..b]`, `set[a..b]`, `mset[a..b]` (`G:147`). Both operands must be
`IntT`, else `expected an integer, but got T` at the operand. The result's
element type is the untyped integer. Nothing relates `a` and `b`: `b <= a`
gives the empty collection, and negative bounds are legal
(`seq[-4 .. -1] == seq[int]{-4,-3,-2}`). No obligation.

T/P/N: seq 2/5/0, set 1/1/0, mset 1/0/0. Typing-only: `seq-range-fail1`
(`true` left), `seq-range-fail2` (`bool` right), `set-range-fail2`,
`multiset-range-fail2`. Also `set-range-fail1` and `multiset-range-fail1`
(`seq[1..4] == set[1..4]`: not comparable), `multiset-range-fail4`
(`mset[a..b] ++ ..`: not sequences), `-fail5` (indexing a multiset) and
`-fail6` (slicing a multiset).

## Membership `elem`

`x elem s` (`G` lexer `ELEM`; parser p41, with `#` and `subset`). It is
left-associative and binds tighter than `==`: `x elem m1 elem m2` is
`(x elem m1) elem m2`, and `m subset m2 == mset[int]{}` is
`(m1 subset m2) == ..`.

| `s` | Typing | Meaning |
|---|---|---|
| `seq[T]` | `ghostComparableTypes(x, T)` | `SeqHas(s, x)` |
| `set[T]` | same | `SetHas(s, x)` |
| `mset[T]` | same | `0 < x # m` (`D:4647`) |
| `dict[K]V` or Go `map` | typing accepts with `K`; the corpus writes `x elem domain(m)` | **refused by this lane**: `Desugar.scala` has no case for a dict |
| ADT | not this lane | |
| other | `expected a ghost collection, but got T` at `s` | |

A Boolean value; no obligation. T/P/N: 14/19/18. Typing-only:
`seq-contains-fail1,2,5`, `multiset-contains-fail1,2,3,6`, `set-contains-fail1,2`.

## Multiplicity `#`

`x # m` (`MULTI: '#'`, p41, left-associative). `comparableTypes(x, m.elem)`,
so an actual integer may be counted (`multiset-multiplicity-simple1`
example1 takes an actual `y`). Result is the untyped integer.

| `m` | Meaning |
|---|---|
| `seq[T]` | domain function `seqMultiplicity` (`L/multiplicity/SeqMultiplicityImpl.scala`) |
| `mset[T]` | the multiset's count of `x` |
| `set[T]` | `x elem s ? 1 : 0` (`E/sets/SetEncoding.scala`) |
| other | `expected a ghost collection, but got T` at `m` |

Facts: `0 <= x # xs <= len(xs)`; `x # seq[y] == (x == y ? 1 : 0)`;
`x # (xs ++ ys) == x # xs + x # ys`; `x elem xs <==> 0 < x # xs`. No
obligation. T/P/N: 7/6/9. Typing-only: `seq-multiplicity-fail1,2`,
`multiset-multiplicity-fail1,2`, `set-multiplicity-fail1,2`.
`multiset-multiplicity-fail3` annotates a declaration whose expression is well
typed ghost code; its error is not from this lane's rules.

## Unordered binary operations

Both operands must be unordered collections (set, mset, dict), else
`expected an unordered collection, but got T` at that operand; then
`mergeableTypes(l, r)`, else `X is not mergeable with Y` at the operator
(`GhostExprTyping.scala:197-206`). `subset` has type `bool`; the others have
the left operand's type.

| Op | Set | Multiset | T/P/N |
|---|---|---|---|
| `s union t` | union | counts add | 7/19/6 |
| `s intersection t` | intersection | counts take the minimum | 5/13/5 |
| `s setminus t` | difference | per element `max(0, a - b)` | 5/6/6 |
| `s subset t` | inclusion | counts compare | 7/7/5 |

A dict operand passes typing but has no encoding upstream: refused by this
lane. `m1 - m2`, `m1 + m2` and `m1 <= m2` on multisets are type errors, not
these operators (`multiset-setminus-fail5`, `-union-fail5`, `-subset-fail6`).
No obligation for a value; proving one of these equalities or `subset` is the
query itself, and it is quantified beyond what a ground query can do for
unknown operands. Typing-only, for each of the four operators in `sets` and
in `multisets`: `-fail1` (left a seq), `-fail2` (right a seq or set/mset mix),
`-fail3` (element types differ), plus files that compare the result with a
different type.

## Sequence operations

| Construct | Typing | Meaning | T/P/N | Obligation |
|---|---|---|---|---|
| `xs ++ ys` (`PLUS_PLUS`) | both `seq`, `mergeableTypes`; else `expected a sequence, but got T`, `X is not mergeable with Y` | concatenation | 2/3/1 | none |
| `xs[i]` | `xs: seq[T]`, `i: IntT`, else `I index is not a proper index of B` | `SeqAt(xs, i)`, total | 20/13/15, all indexing | **yes**, see below |
| `xs[i := v, j := w]` (`G:153`) | base a `seq[T]` or `dict[K]V`, else `expected a sequence or mathematical map, but got T`; each index `IntT`, else `expected an integer type but got T`; each value `assignableTo(T)`; clauses nest left to right (`D:4657-4663`) | nested update | | **yes**, per clause |
| `xs[a:b]` | `a`, `b` optional `IntT`; no third component | with both: `take(drop(xs, a), b - a)` (`D:2886-2891`); with one: that operation | 4/6/0 | none (clamped) |
| `xs[i] = v`, `d[k] = v` (statement) | rewritten to `xs = xs[i := v]` (`SequenceEncoding.scala:58-62`, `MathematicalMapEncoding.scala:41`); `raw_coll_assign.go` does the same | | | as the update |

Index bounds: Viper checks `SeqIndex` and `SeqUpdate` itself; Gobra only
back-translates (`reporting/DefaultErrorBackTranslator.scala:54-57`) into
`seq_index_negative_error` and `seq_index_exceeds_length_error`. Gobra's
source for that check is not in this tree, so what is pinned is the corpus:
a value use of `xs[i := v]` fails (`seq-update-fail5,6,8`), and the statement
form fails the same way. This lane records the two checks for every index and
update clause, negative first, through `r.check`, before using the value,
under the id of the enclosing statement kind:

| Enclosing statement | Gobra error id | Corpus |
|---|---|---|
| assignment, declaration | `assignment_error` | `seq-index-fail4,5`, `seq-update-fail5,6,8` |
| `if` condition | `conditional_error` | `seq-index-fail7,8` |
| `for` condition | `for_loop_error` | `seq-index-fail9,10` |

Out of range, `SeqAt` and `SeqUpdate` keep a value (the API's unspecified
value, and `xs` itself), so nothing else in the function may depend on it.
Typing-only: `seq-index-fail1` (`xs[true]`), `-fail2` (`xs:int`),
`seq-update-fail1..4`, `seq-slice-fail2,3,4`. `seq-slice-fail5,6` are
`parser_error` and belong to the frontend parser.

Sequence facts the ground files need: `len(xs ++ ys) == len(xs) + len(ys)`;
`xs[a:b] == take(drop(xs, a), b - a)` with both bounds clamped, never take first: for `a < 0` the two orders differ (`len(xs[-1:2])` is 3, not 2, when `len(xs) == 3`; review finding F12) (`seq-slice-simple1`
example6: `[-10:]`, `[:1000]`, `[-100:100]`, `[100:-100]`);
`xs == xs[:n] ++ xs[n:]`; membership of a range (`x elem seq[0..n] <==> 0 <= x < n`);
`(xs ++ ys)[i] == xs[i]` under `i < len(xs)`.

## Conversions

| Construct | Accepted operand types (`GhostExprTyping.scala:186-192,217-246`) | Result |
|---|---|---|
| `seq(x)` | seq, array, slice, ghost slice, variadic, option | `seq[T]` |
| `set(x)` | seq, set, option; **not** mset | `set[T]` |
| `mset(x)` | seq, mset, option; **not** set | `mset[T]` |
| `dict(m)` | a Go `map[K]V` | `dict[K]V` |
| `seq[a..b]`, `set[a..b]`, `mset[a..b]` | the range, wrapped (`G:1483-1490`) | |

A set or a sequence operand is accepted but its result function
(`GhostExprTyping.scala:328-341`) names a wider set: the well-definedness
rule governs, so `set(mset)` and `mset(set)` are type errors. An option
operand first becomes a sequence of zero or one elements (`D:4690-4725`):
`opt2seq(o) == (optIsNone(o) ? Seq() : Seq(optGet(o)))` (`L/tos/OptionToSeqImpl.scala`).

T/P/N: `seq(` 2/3/2, `set(` 8/5/5, `mset(` 8/5/5, `dict(` 0/1/0.
Typing-only: `seq-convert-fail1`, `set-convert-fail1,2,4,5,6,9,12`,
`multiset-convert-fail1,2,3,4,7,8,12`. `seq-convert-fail3` and
`multiset-convert-fail8` annotate a call or a ghost result whose argument is
ghost code: the ghost-separation rule, not a collection rule.

Facts: `x elem set(xs) <==> x elem xs`; `x # mset(xs) == x # xs`;
`mset(xs ++ ys) == mset(xs) union mset(ys)`; `set(xs ++ ys) == set(ys ++ xs)`;
`set(seq[a..b]) == set[a..b]`.

## Length

`len(c)` for a collection `c` is the untyped integer and needs `isPureExpr(c)`
(`T/ExprTyping.scala:586-597,1192-1198`). No obligation.

| Operand | Fact a ground file needs | File |
|---|---|---|
| seq literal | number of elements; `1 + max key` | `seq-length-simple1`, `seq-literal-simple2` test5 |
| set literal | number of distinct elements | `set-cardinality-simple1` |
| mset literal | number of elements | `multiset-cardinality-simple1` |
| range | `max(0, b - a)` | `seq-range-simple1` ex.5,6 |
| concatenation | sum of lengths | `seq-length-simple1` ex.2 |
| multiset union | sum of lengths | `multiset-cardinality-simple1` ex.4 |
| set union with a singleton | `len(s union set[int]{42})` | `set-cardinality-simple1` ex.4 |
| `seq(o)` | `len(seq(o)) <= 1` | `options-simple2` test3 |

T/P/N: 7/20/12 over the four collection types. Typing-only:
`multiset-cardinality-fail1,2`, `seq-length-fail1` (`len(n)` on an `int`),
`seq-length-fail2`, `set-cardinality-fail1`. `seq-length-fail3` is `cap`,
not this lane.

## Options

| Construct | Typing | Meaning | T/P/N | Obligation |
|---|---|---|---|---|
| `none[T]` | `isType(T)` | `optNone()` | 1/4/3 | none |
| `some(e)` | any `e` | `optSome(e)` | 1/4/4 | none |
| `get(o)` | `o: option[T]`, else `expected an option type, but got T` | `optGet(o)` | 0/3/3 | none |
| `o1 == o2`, `!=` | `ghostComparableTypes` | domain equality | | none |

Axioms (`L/options/OptionImpl.scala`): `optGet(optSome(e)) == e` and
`!optIsNone(optSome(e))`; `!optIsNone(o) ==> o == optSome(optGet(o))`;
`optIsNone(optNone())`; `o == optNone() || exists e. o == optSome(e)`.
`get(none)` is unspecified and Gobra reports nothing for it: `options-fail6`
is a plain `assert_error`, and `options-fail1` reads `get(opt)` with no
precondition and fails only at the assertion. So this lane records no check
for `get`; the value is the solver's unspecified one and proves nothing.
Typing-only: `options-fail1` (ghost type without `ghost`), `options-fail2`
(`none[bool]` into `option[int]`), `options-fail3` (`some(false)`).

## Maps

Ten files. `maps-fail1` and `maps-fail3` are Go `map` typing (comparable
key, `make`, `&m[k]`, purity of a literal): not this lane.

`dict[K]V`: `d[k]` is Viper's `MapLookup`, with the condition `k in
domain(d)`, reported as `map_key_not_contained` (review F34;
`math-maps-fail1` test2). `d[k := v]` is `MapUpdate`, with no condition.
`domain(m)` is the key set; `len(d)` its size; a literal's keys must be
distinct (`repeated_map_key_reason`). `math-maps-simple2` names `range(m)`
for the value set: typed, and refused in the lowering until `solver/logic`
has a value set of a dictionary (REQUESTS.md section 10). `x elem m` for a
Go `map` compares with the key type (review T23).

## What is not in the corpus

Sequences: `head`, `tail`, `drop(n)`, `take(n)`, `indexof`, `slice` as
functions, `update(..)` as a function. Options: `match`. Sets: `cardinality`
as a function, `min`, `max`, `remove`, `contains`. This lane refuses them
until a file needs one.
