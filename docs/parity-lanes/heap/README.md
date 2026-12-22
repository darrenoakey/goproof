# Heap lane: pinned matrix and controls

Status: **written, not compiled**. Nothing here has run. Expectations come
from upstream `ExpectedOutput` annotations and from this lane's reading of
upstream `d2c5af5`, as `RESOURCES.md` says. `goproof-parity -heap` is
planned in `cmd/goproof-parity/`; until it exists nothing replays these.

## The eleven upstream files

Copied byte for byte from `upstream/gobra-d2c5af5/src/test/resources/regressions/features`;
`manifest.json` pins the sha256 of each and every annotated site. Each
annotation was parsed from the source and cross-checked against the
`3be3e69` survey (`evidence/packages/3be3e69/all-upstream.json`); all agree.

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

Every file here is outside what the raw loaders decide today (all 1182 rows
are `undecided` at `3be3e69` except 36 that belong to other lanes).

## The controls

Ours, not upstream's. **No upstream run confirms any of them.** Each isolates
one rule of `RESOURCES.md` and names what a wrong verifier does. `[corrected]`
marks a rule the integrator corrected in `32d33c2`'s successor.

| Control | Rule | Expected |
|---|---|---|
| `alias-charge-once` | §4 rule 3 | `client` proves; a read through `q` after `half(p)` is allowed also when `p == q` |
| `alias-sum-write` | §4 rule 3 | with `acc(x,1/2) && acc(y,1/2) && x == y`, `*x = 1` proves |
| `alias-sum-write-noeq` | §4 rule 3 | without `x == y`, the write is refuted: `assignment_error:permission_error` |
| `nil-deref` | §4 rule 2 [corrected] | `read` refuted with `…:permission_error` at 15 |
| `charged-twice` | §4 rule 4 | `client` refuted: `precondition_error:permission_error` at 17 |
| `sum-above-full` | §8 | `over` unknown: an inconsistent precondition proves nothing |
| `read-after-giveaway` | §5 | line 14 holds; line 17 refuted: `assert_error:permission_error` |
| `loop-without-frame` | §6 step 2 [corrected] | `*x = 2` refuted: `assignment_error:permission_error` |
| `paths-not-joined` | §6 [corrected] | the write after the `if` refuted: `assignment_error:permission_error` |
| `frame-invariant-values` | §3 values, §6 step 4 [corrected] | `x.val == 1` known after the loop; the assert proves |
| `wildcard-from-h` | §1, §4 [corrected] | read allowed, write refuted at 14, `n == 7` refuted at 15 |
| `instance-args-equal` | §7 [corrected] | `unfold holds(y)` succeeds under `x == y`; the write proves |
| `instance-args-notequal` | §7 [corrected] | without the equality, `unfold_error:permission_error` |

`instance-args-*` need `pred`, which is `abstraction`'s; they pin the
store's rule and wait for that lane.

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
