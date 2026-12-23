# Go maps

Lane `collections`. Status: **written, not compiled, not run.** Code:
`F/raw_coll_gomap.go`. Line numbers without a file are those of
`translator/encodings/maps/MapEncoding.scala` at `d2c5af5`.

## 1. What a map is

A map value is a reference (`:46-51`), here a `heapPointer`, and nil is the nil
reference. What it refers to is one field, `underlyingMapField`, that holds a dictionary
(`:413-425`). Here that is one cell of the heap's store: a `HeapLoc` with the map's own
reference and the sort `DictOf(K, V)`. The store keeps a term of any sort in a cell, so it
can hold a dictionary and nothing in it had to change.

From that alone, with no rule of this lane:

| Question | Answer |
|---|---|
| Permission | `acc(m, p)` is `p` of the cell (`:338-352`). Reading needs some, writing all of it |
| Two names of one map | equal references, so one cell: the store compares references as terms |
| A write | replaces the whole dictionary by one with the entry (`:317-331`), so it needs the permission to all keys |
| A loop | its body has only the cell that the invariant gives, with an unknown dictionary; after it, what the invariant says |
| A call | the callee's `requires acc(m)` takes the cell; a part that stays with the caller keeps the content, else it is unknown after the call |
| What a read depends on | the store at that moment: `ReadTerm` of the cell. No function has the reference alone as its argument, which was the fault of request 21 of lane types |

## 2. Rules of maps

| Construct | Meaning | Lines |
|---|---|---|
| nil, zero value | the nil reference | `:69-72` |
| `m == nil`, `m != nil` | equality of references; typing allows no other comparison | |
| `m[k]` | `k` in the domain, and `m` not nil: the entry; else the zero value of `V`, never an error | `:88`, `:380-399` |
| `v, ok := m[k]` | the same, and whether the key was there | `:235-258` |
| `len(m)` | 0 for nil, else the size of the domain | `:74-86` |
| `k elem m` | false for nil | `:90-103` |
| `domain(m)` | empty for nil | `:105-115` |
| `dict(m)` | the dictionary; nil is **not** asked for, so `dict` of a nil map is a permission error | `:129-130` |
| `m[k] = v` | `assignment_error:permission_error` without all of the permission, so always for nil | `:317-331` |
| `make(M, n)` | `0 <= n`, else `make_precondition_error` | `:204-233` |
| `M{k: v, ..}` | all keys different, else `assert_error:repeated_map_key_reason` | `:260-300` |

Each read but `dict(m)` asks for the permission only if `m` is not nil.

**Keys that cannot be compared.** Typing refuses a key type that never can be. For an
interface, or a struct with one in it, each lookup, `elem`, assignment and literal entry
checks it: `assert_error:key_not_comparable_reason`, whatever the statement
(`:429-443`, `StructEncoding.scala:251-270`). The check is `absRun.comparable`.

## 3. Keys and values as terms

`collPartOf`: `int`, `bool`, pointers, interfaces, maps, slices, strings, and structs of
these. A struct is a datatype of the solver with one constructor, so a struct read from a
map is its fields and nothing else. Refused, so the file stays undecided:

- sized integers: nothing says that an entry of an unknown map is in range, and a
  counterexample could have one that is not;
- arrays (the same, for the length), floats, functions, channels;
- keys with a blank field, which Go does not compare;
- `domain(m)` and `dict(m)` where the collections use another sort than a map, such as
  for pointers and structs.

## 4. Not here

- `delete(m, k)`: Gobra has none. The word is in neither its grammar nor its sources, and
  no fixture uses it. `feForeign` refuses the name, and that stays.
- `range(m)`: the solver has no value set (REQUESTS.md 10).
- `acc(m)`, a map in a field or in a variable declared with `@`: two hunks in the heap's
  file (REQUESTS.md 13).
- a map in an interface (REQUESTS.md 14), `for k, v := range m` (flow refuses it in the
  typing), `let v, ok := m[k] in ..` (front end), `forall k :: k elem domain(m) ==>
  acc(m[k])` (quantified permission, heap).
