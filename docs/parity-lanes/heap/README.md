# Heap lane: pinned matrix and controls

Status: **written, not compiled**. Nothing here has run. Expectations come
from upstream `ExpectedOutput` annotations and from this lane's reading of
upstream `d2c5af5`, as `RESOURCES.md` says. `goproof-parity -heap` is
planned in `cmd/goproof-parity/`; until it exists nothing replays these.

## The thirteen upstream files

Copied byte for byte from `upstream/gobra-d2c5af5/src/test/resources/regressions`;
`manifest.json` pins the sha256 of each and every annotated site. Each
annotation was parsed from the source and cross-checked against the
`3be3e69` survey (`evidence/packages/3be3e69/all-upstream.json`) and the
inventory (`lane-inventory` `df741de`, `blockers.json`); all three agree on
every byte and every site.

| File | Verdict | What it decides |
|---|---|---|
| `fields/simple1` | verified | a caller keeps half and so keeps the value across a call |
| `fields/simple2` | verified | an amount from a named constant, `dividend/2` |
| `fields/simple3` | verified | amounts from two constants; a write with full permission |
| `fields/fail1` | 3 sites | halves and quarters given away until a read fails (`permission_error`, 16 and 26); `assert false` (33) |
| `fields/fail2` | 2 type errors | Boolean operands in an amount |
| `fields/fail3` | 2 sites | division by zero, literal and named: `contract_not_well_formed` |
| `fields/wildcard-fail1` | 1 site | a wildcard never allows a write: `assignment_error:permission_error` |
| `fields/wildcard-simple1` | 1 site | a wildcard allows a read; only `assert false` fails |
| `fields/wildcard-simple2` | 1 site | a loop invariant that re-states the value keeps it |
| `structs-simple5` | verified | a method with a ghost `perm` parameter, `noPerm < p <= writePerm`, called at `1/2` |
| `structs/literals` | 1 site | `&list{42, nil} == nil` is false |
| `issues/000008` | verified | the smallest heap file: `requires acc(p)` and an empty body |
| `issues/000026-2` | verified | two fields, one a pointer: a read through `l.next.val` |
| `zero_sized_equality/equality` | 5 sites | `x == y \|\| x != y` is not known for pointers to types of size zero (T54) |
| `features/strings/strings0` | verified | a string in memory, read through its address (`sharedStrTest`); its two conversions need quantified permission |
| `features/arrays/array-ownership-simple1` | verified | `share` of parameters and results: permission to the elements, and a write that the postcondition sees |
| `features/arrays/array-index-simple6` | verified | a shared result, read by the caller |
| `issues/000009` | verified | the address of a shared parameter |
| `issues/000475-1` | verified | a method that writes through its receiver, called on a shared parameter and a shared receiver |
| `features/defer/defer-simple-02` | 3 sites | a deferred call that writes to a shared result after the return |

## Against the inventory

`blockers.json` names, for each file, every construct outside the fragment
and the lane that owns it. Over these thirteen:

- **Heap's own, five:** `acc`, `address-of`, `permission-amount`, `pointer`,
  `nil`. This lane writes them.
- **The frontend's, and in every file of the slice:** `struct-type`; and
  `blank-identifier`, which is the `_` of a wildcard amount. So **not one of
  these files can agree until the frontend lands those two**, however
  complete the heap store is.
- **`structs-simple5` also needs `ghost`, `method` and `named-type`.** It is
  pinned because its permission rule (`acc(t, p)` for a receiver, `noPerm <
  p <= writePerm`) is this lane's; it cannot agree before frontend does.
- **`wildcard-simple2` needs the loop rule** (`REQUESTS.md`): the executor
  refuses a loop with an invariant while the state has a store.

The inventory's own query (`acc, address-of, permission-amount, pointer, nil,
struct-type, blank-identifier`) reaches 29 files, ten of them in this slice.
The other nineteen were read and **not** pinned: sixteen are value structs
(`var a Cell`, `Cell{}`, embedded fields, whole-struct literals), which is
`frontend`'s `struct-type` with at most an `&`; one (`issues/000018`) is a
loop with an invariant; one (`import/struct_import`) is a package import of
a value struct; one (`blank-identifier-fail1`) is the frontend's own. They
are named in `manifest.json` under `inventory_cross_check`, so the reason is
on record and the list can be revisited when frontend lands.

Every file here is outside what the raw loaders decide today (all 1182 rows
are `undecided` at `3be3e69` except 36 that belong to other lanes).

## The controls

Ours, not upstream's. **No upstream run confirms any of them.** Each isolates
one rule of `RESOURCES.md` and names what a wrong verifier does. `[corrected]`
marks a rule the integrator corrected in `32d33c2`'s successor.

| Control | Rule | Expected |
|---|---|---|
| `alias-charge-once` | charged per cell by term equality | client PROVES: half gives back what it takes, so the read through q at line 18 holds also when p == q |
| `alias-sum-write` | held is a sum | write at line 15 proves with acc(x,1/2) && acc(y,1/2) && x == y |
| `alias-sum-write-noeq` | held is a sum | write at line 9 refuted: assignment_error:permission_error |
| `alias-write-then-false` | removal updates every chunk by term [F3] | write at line 16 allowed; assert false at line 17 REFUTED: assert_error:assertion_error |
| `nil-deref` | nil is a permission failure [corrected] | read at line 17 refuted: permission_error |
| `charged-twice` | working copy | client refuted at line 13: precondition_error:permission_error |
| `sum-above-full` | inconsistent entry | over unknown; the assert is at line 16 |
| `read-after-giveaway` | a value is not restored | line 17 holds; line 19 refuted: assert_error:permission_error |
| `loop-without-frame` | body from invariants alone [corrected] | write at line 14 refuted: assignment_error:permission_error |
| `paths-not-joined` | two paths are never added [corrected] | write at line 12 refuted: assignment_error:permission_error |
| `frame-invariant-values` | s3 values, s6 step 4 [corrected] | assert at line 18 proves |
| `wildcard-from-h` | 0 < c < h [corrected] | read at line 12 allowed; write at line 13 refuted: assignment_error:permission_error; assert at line 14 refuted: assert_error:permission_error |
| `instance-args-equal` | instances by argument equality [corrected] | unfold at line 17 succeeds; write at line 18 proves |
| `instance-args-notequal` | instances by argument equality [corrected] | unfold at line 12 refuted: unfold_error:permission_error |
| `frame-stale-value` | s3 values on each chunk's own amount; integrator review | write at line 15 proves; assert at line 17 REFUTED: assert_error:assertion_error (proved by a store that states the value rule on held(l)) |
| `negative-amount` | 0 <= amount before every inhale and exhale; integrator review | exhale at line 14 fails: exhale_error:negative_permission_error; the write at line 15 is never proved |
| `read-alias-order` | one constant, a fact per chunk that may be at l; integrator fourth review | PROVED: the read n := *x at line 11 and assert n == 1 at line 12; y's chunk comes first and may be x |
| `read-after-exhale` | no numeral amount needed; integrator fourth review | PROVED: the assert *x == 1 at line 13 after take(x) at line 12; x kept half throughout |
| `read-same-twice` | s5 Inhale always stores a value; integrator fourth review | PROVED: a == b at line 13 over the two reads at lines 11 and 12; acc(x) is inhaled with no value known |
| `field-pointer-plain-pointer` | &p.f is field(p); FINDINGS F22 | POSITIVE, PROVED: set(&p.val) at line 16 passes acc(x) in set at line 21; p.val and *x are one cell when x == &p.val (the program of F22) |
| `two-fields-apart` | s3 one form for each cell; integrator F22 | POSITIVE, PROVED: the write p.a = 1 at line 19 takes only p.a; assert p.b == 7 at line 20 holds. The fields differ through held <= 1 with 1 at each, not through the inverses |
| `slice-element-is-array-element` | a is always an array, never a slice; integrator review | t := s[1:] at line 14 and t[0] = 5 at line 15 write s[1]: assert s[1] == 5 at line 16 PROVED; assert s[1] == 3 at line 17 (the old value) REFUTED: assert_error:assertion_error |
| `wildcard-on-one-path` | a definition holds on every path; integrator correction | the invariant at line 15 exhales a wildcard; takeStar at line 18 takes one where held > 0; giveAll at line 20 leaves held == 0 on its path; assert *x == 1 at line 23 is REFUTED: assert_error:permission_error. A definition 0 < c < h states 0 < held on the empty path and proves it |
| `empty-struct-no-cell` | s3 a pointer to a struct without fields is refused; PROOFS2 P1 | assert p != nil at line 10 REFUTED: assert_error:assertion_error. Undecided is accepted until acc of such a struct has a meaning; proved never is |
| `struct-is-its-fields` | a struct in memory is its fields; PROOFS2 P2 | set PROVED, with the write at line 14; the refute at line 19 FAILS: refute_error:refutation_true_error |
| `store-reads-site` | an assignment sets its site before its operands are read; PROOFS2 P3 | the read of *y at line 8 FAILS: assignment_error:permission_error |
| `store-adds` | x op= e is x = x op e | adds PROVED; the ++ at line 17 FAILS: assignment_error:permission_error |
| `shared-variable` | a variable declared with @ is memory, and its name holds the reference | the asserts at lines 14 and 30 PROVED; the old value at line 15 REFUTED: assert_error:assertion_error; the read at line 24 FAILS: assert_error:permission_error |
| `field-of-field` | s3 one form for each cell, for a path of several fields | POSITIVE, PROVED: the assert at line 23 |
| `struct-memory` | a struct in memory is its cells, for every way to make one | the asserts at lines 21, 24, 28, 33 and 48 PROVED; the write at line 38 FAILS: assignment_error:permission_error; the read at line 49 FAILS: assert_error:permission_error |
| `slice-of-shared-array` | s3 a slice is a view of an array | the asserts at lines 10, 13 and 14 PROVED; the old value at line 15 REFUTED: assert_error:assertion_error |
| `make-beyond-length` | make says nothing of the elements between length and capacity | the asserts at lines 10 and 13 PROVED; the assert at line 14 REFUTED: assert_error:assertion_error |
| `slice-of-nil-array` | the length of an array behind a pointer is known only if the pointer is not nil | the slice at line 9 FAILS: precondition_error:assertion_error; known PROVED, with the assert at line 15 |
| `slice-may-have-nil-array` | the axioms of a slice, and nothing more | the asserts at lines 9 and 15 PROVED; the read at line 10 FAILS: assert_error:permission_error |
| `empty-array-no-cell` | an array in memory is its elements; PROOFS2 P1 | assert p != nil at line 8 REFUTED: assert_error:assertion_error |
| `zero-size-copy` | equality of pointers to a type of size zero is unknown; TYPING T54 | the asserts at lines 17, 22 and 27 FAIL: assert_error:assertion_error. Undecided is accepted; proved never is |
| `zero-size-nil` | a comparison with the literal nil is exact for every pointer; TYPING T54 | the asserts at lines 9 and 10 PROVED; the assert at line 14 REFUTED: assert_error:assertion_error |
| `empty-literal` | the array of a slice literal is not nil, and its length is the capacity; PROOFS2 P16, P17 | POSITIVE, PROVED: the asserts at lines 11, 12 and 17 |
| `whole-struct` | a whole struct or array is read from and stored to its cells | the asserts at lines 22, 26 and 30 and store PROVED; the assert at line 31 REFUTED: assert_error:assertion_error; lines 42 and 47 FAIL: assignment_error:permission_error |
| `whole-array-load` | a whole array is read by a conversion with a precondition | the read at line 9 FAILS: load_error:permission_error |
| `literal-index-after-key` | the index of an element without a key, where Gobra and Go differ | the assert at line 10 FAILS: assert_error:assertion_error. Undecided is accepted; proved never is |
| `memory-not-nil` | memory of a variable declared with @ is not nil, that of new is so only by its cells; PROOFS2 P17 | the asserts at lines 18, 20 and 22 PROVED; the asserts at lines 27 and 32 FAIL: assert_error:assertion_error. Undecided is accepted for these two; proved never is |
| `array-self-store` | a whole array is stored after its permission was given away; PROOFS2 P18 | the assert at line 13 FAILS: assert_error:assertion_error. Undecided is accepted; proved never is. The assert at line 20 PROVED |
| `ghost-pointer` | a ghost pointer is a reference as any other | the asserts at lines 17 and 20 PROVED; the assert at line 21 REFUTED: assert_error:assertion_error; the write at line 27 FAILS: assignment_error:permission_error |
| `quantified-cells` | s11 Quantified permission | the asserts at lines 14 and 15 PROVED; the assert at line 16 REFUTED: assert_error:assertion_error; the read at line 23 and the write at line 30 FAIL: assignment_error:permission_error |
| `quantified-given-away` | s11 Quantified permission | the assert at line 17 PROVED; the read at line 18 FAILS: assert_error:permission_error; the call at line 24 FAILS: precondition_error:permission_error |
| `quantified-apart` | s11 Quantified permission | the assert at line 14 PROVED; the write at line 21 FAILS: assignment_error:permission_error. That its first function is PROVED is not confirmed: the sources here do not show that Silicon uses the bound of 1 for quantified chunks |
| `quantified-not-injective` | s11 Quantified permission | the assert at line 10 FAILS: assert_error:qp_assertion_not_injective. Undecided is accepted; proved never is |
| `quantified-loop` | s11 Quantified permission | the asserts at lines 11 and 18 PROVED; the assert at line 28 REFUTED: assert_error:assertion_error |
| `share-parameter` | a shared parameter or result is a copy of it in memory (Desugar.scala:674-725) | the asserts at lines 23 and 49 and kept PROVED; the postcondition at line 28 REFUTED: postcondition_error:assertion_error; the read at line 37 FAILS: assert_error:permission_error |
| `share-result` | a shared parameter or result is a copy of it in memory (Desugar.scala:674-725), and a result is read from it at the end | by, named and the assert at line 25 PROVED; the return at line 33 FAILS: assignment_error:permission_error; the result at line 36 FAILS: assignment_error:permission_error |
| `quantified-outside-given` | s11 Quantified permission; PROOFS2 P22 | the call at line 17 PROVED; the write at line 18 FAILS: assignment_error:permission_error |
| `quantified-outside-held` | s11 Quantified permission; PROOFS2 P22 | POSITIVE, PROVED: the write at line 10 |
| `quantified-named-value` | s11 Quantified permission; PROOFS2 P23 | the write at line 13 PROVED; the write at line 14 FAILS: assignment_error:permission_error |
| `pointer-from-interface` | a place behind a type assertion; TYPING T71 | POSITIVE, PROVED: the assert at line 14. Undecided is accepted; refuted never is |
| `share-return-in-loop` | a return writes a shared result where it stands; PROOFS2 P25 | the return at line 12 FAILS: assignment_error:permission_error; kept and deferred PROVED |
| `share-slice-in-contract` | a contract with the address of a shared name is refused; PROOFS2 P26 | UNDECIDED: no type error at line 7 |
| `string-in-memory` | a string in memory is one cell (types request 19) | the asserts at lines 17, 19 and 22 PROVED; the assert at line 23 REFUTED: assert_error:assertion_error; the write at line 28 FAILS: assignment_error:permission_error |
| `ghost-slice` | a ghost slice is a slice as any other (types request 22) | the asserts at lines 12 and 15 PROVED; the assert at line 16 REFUTED: assert_error:assertion_error |

`instance-args-*` need `pred`, which is `abstraction`'s; they pin the
store's rule and wait for that lane. `read-alias-order`, `read-after-exhale` and `read-same-twice` are the three POSITIVE controls of the integrator's fourth review: a store that loses values is as wrong for parity as one that invents them, so each must be proved. `two-chunks-one-cell` is the integrator's review of the first store draft: two chunks at one cell, exhale 3/4, must leave 1/4. `alias-write-then-false` is the program
of `review/FINDINGS.md` F3: a false proof the first `RESOURCES.md` allowed.

`nil-deref`'s id is this lane's claim, from `predicates/mpredicates-nil-receiver.gobra:35`
and the encoding of `c.val` as a bare field access. No upstream fixture
annotates a plain read through nil. If upstream says otherwise, the control
changes, not the fixture.

## Regenerating

`manifest.json` is written by hand once and then frozen. To re-derive the
sha256 of a file:

```sh
python3 -I -c 'import hashlib,sys;print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' docs/parity-lanes/heap/reference/simple1.gobra
```

The command that replays this matrix will refuse a file whose digest differs
from `manifest.json`, and a manifest with fewer cases than this table.
