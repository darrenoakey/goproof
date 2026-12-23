# Collections from arrays and slices: `seq(a)`, `seq(s)` and their uses

Lane `collections`. Status: **rule, interface, and the three functions of
section 5 unwired.** The heap lane built the interface of section 4
(`sliceReadable`, `af47826`). `raw_coll_convert.go` has `collSliceToSeq`,
`collSeqPosition` and `collArrayToSeq`, each taking the state in and
returning it. They are not called from `collConvertTerm` yet: the heap lane
makes a `heapSlice` in one place today, the fresh at a loop head, so a slice
parameter or `make([]T, n)` has no slice value to convert. Wiring it now
would be a path nothing can exercise. Not compiled, not run.

Sources: `E/slices/SliceEncoding.scala:131-137, 655-703` (`ssliceToSeq`),
`E/arrays/ArrayEncoding.scala:200-228`, `T/ghost/GhostExprTyping.scala`
(`PSequenceConversion`), `D:4680-4689`.

`E/` is `translator/encodings/`, `T/` is `frontend/info/implementation/typing/`.

## 1. Who needs it

34 blocked files have both a collection and an array or slice construct
(`inventory/blockers.json`). The 17 that convert, or convert and use the
result, are pinned in `fixtures.json` under `collections/convert`:

| Directory | Files | Verdicts |
|---|---|---|
| `features/arrays` | `array-convert-simple1, -simple2`, `array-convert-fail4, -fail5, -fail6, -fail7`, `array-literal-simple3`, `array-type-fail4, -fail7` | 4 verified, 4 verification-failure, 3 type-error |
| `features/slices` | `slice-to-seq-simple1, -simple2, -simple3`, `slice-to-seq-fail1, -fail2`, `slice-type-simple1`, `slice-type-fail2, -fail4` | 3 verified, 1 verification-failure, 2 type-error |

The rest of the 34 are examples and issues that mix `len(seq(s))` with a
`[]T` in a larger program; they need other lanes first.

## 2. Typing (Gobra's rule, unchanged)

Only `seq(x)` accepts an array, a slice, a ghost slice or a variadic
(`GhostExprTyping.scala:207-212`). `set(x)` and `mset(x)` take a sequence, an
option or their own kind (`:226-233`), so `set(a)` of an array is a type error and
a program writes `set(seq(a))`. The result's element type is the operand's. This
lane's `collConversion` already types it (`raw_coll_typing.go`). The
type-error files are decided by rules already written: `array-convert-fail6`
(`cap(seq(a))`: a sequence has no capacity), `array-type-fail4` and
`-fail7`, `slice-type-fail2` and `-fail4` (ghost types and element types).

`x elem a` and `x # a` on an array are type errors as well: `:168-181` asks for a
`GhostCollectionType`, a Go map or an ADT. `ArrayEncoding.scala:204-228` has cases for
`set`, `mset`, `elem` and `#` of an array, but the typing lets no program reach
them. Pinned by `controls/array-type-fail.gobra`.

## 3. Meaning: two different things

### 3.1 Array to collection: total and structural

An array that is **not in memory** is lowered (`collContainer` in
`raw_coll_lower.go`): lane types' `tyArray.sequence()` is `toSeq`, for elements of
type `int` or `bool`; any other element type is refused. An array in memory is
refused until `collArrayToSeq` is wired.

`ArrayEncoding.scala:200-212`:

```
R[ seq(a: [n]T) ]    -> toSeq([a], n)
R[ set(a: [n]T) ]    -> seqToSet(toSeq([a], n))
R[ mset(a: [n]T) ]   -> seqToMultiset(toSeq([a], n))
```

`toSeq` is Viper's own: a `Seq[T]` whose length is `n` and whose position
`i` is `Select([a], i)`. There is no precondition of the conversion's own:
"for a shared array, `ctx.expression` already yields the corresponding
exclusive array (which requires read access to all of its elements)". So
the permission error in `array-convert-fail7` (`len(seq(*p))`) is the error
of **reading `*p`**, which is the heap lane's read, with its id.

What the corpus pins, all as solver facts with no quantifier written by
this lane:

| Fact | File |
|---|---|
| `len(seq(a)) == n` | `array-convert-simple1` test2, test7; `array-convert-fail4` refutes `false` under `len(a) == len(seq(a))` being *false*: `len(a)` is `n` for an array and Gobra's `len(a)` here… see 3.1.1 |
| `seq(a)[i] == a[i]` | test6 |
| `seq(seq(a)) == seq(a)` | test5 |
| `seq(a) == seq(b) <==> a == b` | test8 |
| `seq(a) == seq[int]{0, 0, 42, 0}` after `a[2] = 42` | test1 |

#### 3.1.1 A subtlety in `array-convert-fail4`

`requires len(a) == len(seq(a))` then `assert false` is **refuted**. So
upstream does not have `len(a) == len(seq(a))` as a theorem for an array,
or the precondition would be trivially true and `false` still refuted.
It is refuted either way. What matters is that this lane must not **prove**
`false` from it: with `len(seq(a)) == 32` a fact, `len(a) == 32` is the
precondition and `false` is refuted. Correct with the array's length as a
numeral.

### 3.2 Slice to sequence: a function of a snapshot

**[corrected, types request 21]** A Viper function depends on the part of the heap in
its requires, here every cell within the length (`:672`). The first version of
`collSliceToSeq` applied a function to the array, the offset and the length only. Then
`seq(s)` before and after `s[0] = 5` is one term, its item 0 is both values, and
everything can be proved. Nothing called it. Now **each evaluation is a new constant**,
marked incomplete, with the store that it was read in:

- Why not the contents as an argument: no term of the store is what the cells of one
  slice hold. All chunks together would be sound, but a write to another slice changes
  them, and there Gobra knows that the sequence is the same. So that way would need the
  mark as well, for a larger term.
- What is lost: two evaluations without a write between them are not known to be equal
  (`controls/slice-seq-same-simple.gobra`), and an item is known only where
  `collSeqPosition` states it. The mark makes a counterexample that depends on the
  sequence undecided, never an error. So `slice-to-seq-fail2` stays undecided.
- An item is that of the store of the evaluation, not of the store where it is asked
  for: after `prev := seq(s)` and `s[0] = 5`, `prev[0]` is the old value. It is stated
  only for `0 <= i < len(s)`, as in `:694`, and has no permission goal of its own, as
  the conversion had it.

`collArrayToSeq` has no such fault: it builds the sequence from the values that the store
has at that moment, so a write gives another sequence and no write gives the same one.

`SliceEncoding.scala:131-137, 655-703`:

```
function ssliceToSeq_T(s: []T) : seq[T]
  requires  (∃ p. 0 < p) ∧ getCellPerms(s, _, Len)
  ensures   len(result) == len(s)
  ensures   ∀ i :: { result[i] } { loc(s, i) }  0 ≤ i < len(s) ⟹ result[i] === s[i]
  decreases _
```

- No body. The two posts are all that is known.
- The precondition is **some permission to every cell within the length**.
  A call that does not carry it is `load_error:permission_error`
  (`funcAppPrecondition`): `slice-to-seq-fail1` test1.
- `===` is ghost equality, not Go `==` (NaN): the result's positions are
  the stored values.
- Only cells within `len(s)` are read, never within `cap(s)`
  (`slice-to-seq-simple1` test7: `len(s) == 1`, `cap(s) == 3`,
  `seq(s) == seq[int]{s[0]}`).
- Shallow: `[][]int` gives a `seq[[]int]`; `xs[0]` is still a slice, with
  its `len` and `cap` (`slice-to-seq-simple2` test3).
- Snapshot-sensitive: `seq(s)` names the slice's **current** value. After
  `s[0] = 42`, `seq(s)[0] == 42` and `seq(s)[i] == prev[i]` for `i > 0`
  (`slice-to-seq-simple3` test1), and `seq(s) == prev` is **refuted**
  (`slice-to-seq-fail2` test3).
- `len(seq(s)) == cap(s)` is refuted when `len(s) == 1`
  (`slice-to-seq-fail2` test2), and `seq(s) == seq[int]{0, 0}` under
  `len(s) == 2` is refuted (test1): the posts give the length, never the
  values.

A variadic `xs ...int` is a slice (`slice-to-seq-simple1` test9). A ghost
slice (`ghost []int`) is the same function (test8, `slice-to-seq-simple2`
test5).

## 4. The interface with the heap lane

What this lane needs is set by 3.2: a sequence of **unknown** length cannot
be enumerated from reads, so upstream uses a function with posts. This lane
does the same, and it needs three things from the heap lane.

**(1) The slice as a value, as it is now.** `heapSlice{array HeapRef,
offset, length *logic.Term}` (`raw_heap_cells.go:196-220`) is exactly the
triple that upstream's function is applied to.

**(2) A read of one cell, with its obligation.** For every *use* that
names a position (`seq(s)[i]`, `x elem seq(s)`, `x # seq(s)`), this lane
reads that one cell in the store of the evaluation and states the function's post at
that `i`:

```
0 <= i < len(s)  ==>  t[i] == item,   where t is the constant of the evaluation and
                                      item is ReadTerm(cell(s.array, s.offset + i))
                                      of the store of the evaluation
```

That is what is needed, and the heap lane already has the term-level
entry point: `HeapSliceElement(b, array, offset, i, length, elemSort, at)`
builds cell `s[i]`'s location from a `heapSlice` and an index term
(`raw_heap_store.go:144`; `HeapElement` at `:125` for an array in memory),
each with its `first`/`second` facts. This lane calls those. Nothing is
asked under (2).

**(3) The precondition of the conversion itself.** Built by the heap lane
(`sliceReadable`, `af47826`): one term, `forall i :: 0 <= i && i < length
==> 0 < held(elem(array, offset + i))`, over the store's own sum by term
equality, so it holds for `acc(s)` and for the quantified form alike;
nil when the store cannot say. `collSliceToSeq` records it as
`load_error:permission_error`. Two things the heap lane says to
know: the quantified **inhale** (`requires forall i :: ... ==> acc(&s[i])`)
is in no lane yet, so those files stay undecided until it is; and a
`heapSlice` carries its element's sort as a fourth field, which this lane
reads and never constructs.

For an **array**, none of this is needed: `seq(a)` is built from the
array's cells, whose length is a numeral, so this lane reads each cell
`0..n-1` with (2) and states `SeqLit(v_0, …, v_{n-1})`. The array's
permission error is the read's own (`array-convert-fail7`). A large `n`
(`[64]int`, `[32]int` in the corpus) is 64 reads: within reach.

## 5. What is written, in order, once the heap lane answers

1. `arrayToCollection` in `raw_coll_lower.go`: `form:to seq` with the first
   operand an array builds `SeqLit` of the `n` reads; `to set` and `to mset`
   wrap it. Records each read's `held` as `load_error:permission_error`.
2. `sliceToSequence`: a new constant for each evaluation with its length, after (3)'s
   goal is recorded (3.2). Positions are stated at use, per (2).
3. `sliceToSet`, `sliceToMultiset`: `SetToBag`/`SeqToBag` of the function,
   so membership of an unknown position goes through (2).
4. Controls, frozen before the code: `slice-to-seq-fail2` test3 (snapshot),
   `slice-to-seq-fail1` (permission), `array-convert-simple1` test8
   (extensionality), `array-convert-fail7` (the read's error, not the
   conversion's).

## 6. The solver needs nothing new

`SeqLit`, `SeqToSet`, `SeqToBag`, `SeqAt`, `SeqLen` and `Eq` are all in
`solver/logic`. The length and the items of a sequence are definitions of its constant,
which join only what mentions it. No quantifier is written by this lane.
