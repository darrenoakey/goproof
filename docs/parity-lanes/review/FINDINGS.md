# Review findings

Everything here is from reading. Nothing was compiled or run, so each input is a
prediction to be confirmed after the hold. "False proof" means native would
answer proved for a program that is wrong. "Parity" means a true answer that is
not upstream's.

| | Severity | Where | State |
|---|---|---|---|
| F12 | false proof | `xs[a:b]` in the collections lane and `solver/API.md` | fixed in `b252fba` and `3ab3e80`, read |
| F13 | false proof, once closures arrive | calls inside expressions in a loop | fixed in `7040cd6`, read |
| F2 | false proof | package names in the prover | fixed in `f75ff7c` and `7040cd6`, read |
| F14 | false proof, once the shared path is set | `orShared` overrules refusals | fixed in `7040cd6`, read: both the prover and the call check refuse a name used twice |
| F1 | false proof | `solver/logic` `Fresh` | fixed in `c1f6936` |
| F3 | false proof, in a design | removal from the heap | fixed in the design, `INTEGRATION.md` section 3 and heap `b49c0b7`; no code yet |
| F5 | false proof, once other statements arrive | `loopWrites` | fixed in `46e58d9` and `7040cd6`, read |
| F4 | parity, wrong proofs | loops without invariants are run | fixed in `cbf63be` |
| F6 | medium | `jumpState.with` drops unknown values | fixed in `cbf63be` |
| F7 | medium | contradictory assumptions | the entry and the two forms: fixed in `cbf63be`, `7476fe9`. That every added fact is true remains a duty of each lane |
| F8 | medium | a store first made inside a loop | rule written, `INTEGRATION.md` section 2 |
| F9 | low | `solver/logic`: `Distinct`, `Err`, triggers | fixed in `c1f6936` |
| F10 | low | deep recursion in `unrolled` | gone with F4 |
| F11 | low | import lookup differs from upstream | fixed in `cbf63be` for include directories |
| F17 | wrong proofs (parity) | `return` in a loop reads its operands with the frame | fixed in `ce25391`, read; its second part is F21 |
| F18 | crash, once `switch` arrives | `jumpTarget` cannot describe a `switch` | fixed in `ce25391`, read; a `switch` is no target since `cd8f42d` |
| F19 | **false proof** | heap `Facts` and `Value` use chunks that hold nothing | in `8529c41`; fixed in `e14c5f2`, read. Do not merge `8529c41` alone |
| F20 | false proof if a caller forgets it | heap: `0 <= amount` and the wildcard fact are left to the caller | the rule is in `INTEGRATION.md` section 3 (`73ea167`), right as written; the code was not read again |
| F21 | wrong proofs (parity) | `return b, a` on the shared path | fixed in `26ee7ea`, read: `feLowered.statement` refuses it |
| F22 | false refutation | `&p.f` and a pointer to the same cell | decided in `73ea167`, one reference term for each cell; see F26 |
| F23 | none | a bare `decreases` in a cycle | withdrawn: I was wrong, see below |
| F24 | low | trigger matching counts variables | fixed in `51b8de1` and `7e841c8`, read |
| F25 | false proof if a loader errs | `CycleRule` is a promise that nothing checks | fixed in `2294bd1`, read: `mayCycle` admits only what the jump executor lowered |
| F26 | false proof, depending on how it was read | `INTEGRATION.md` section 3: `len(a)` in the element facts; slices | fixed in `cb62c0d`, read: nil is excluded, `elem(nil, i) == nil`, and `a` is never a slice. Open: `m = l` for two sorts |
| F27 | build | `boolKey` is called and does not exist | fixed in `19f877c`, read: `feSameLinear` says no for terms |
| F28 | medium | the checker can find code invalid and say nothing | fixed in `19f877c`, read: `unexplained` |
| F29 | medium | a member hook promises more than is checked | fixed in `19f877c`, read: `uncovered`; proofs that an assignment calls for are F33 |
| F30 | medium | a name that no handler read passes ghost separation in silence | fixed in `19f877c`, read |
| F31 | type error on accepted code | `var x = 5` has type `int` instead of Gobra's `integer` | open: `raw_fe_walk.go`, `variables`; handed to `lane/review-typing` |
| F32 | **false proof** (upstream: `type_error`) | the package lane does not check that a constant fits its type | open, reachable today: `raw_package_check.go`, `raw_flow_forms.go` |
| F33 | medium | proofs that an assignment to an interface calls for are not counted | fixed in `d0dd4b1`, read: `absProofs` makes one for every recorded need, or the file is refused |
| F34 | **wrong proofs** | `d[k]` of a dictionary without a check that `k` is a key | fixed in `6c05908`, read: `map_key_not_contained` is recorded before the value |
| F35 | crash | `set(o)` and `mset(o)` of an option | fixed in `6c05908`, read: the element sort comes from the operand's checked type |
| F36 | build, lost verdicts | `raw_coll_lower.go`: positions, `collArgs(f, -1)`, a constant bad index | fixed in `6c05908` and `855fdae`, read: `r.at` throughout, updates lowered, a failed bound goes on with the point recorded, literals over `1<<16` refused |
| F15 | low | `smt.Check` tells Holds by a nil model and a nil error | fixed in `3ab3e80`, read: Holds is returned only at UNSAT |
| F38 | medium, before interface calls are lowered | no `receiver_is_nil` check on a call through an interface | fixed in `d0dd4b1`, read: `absThrough` checks it first; connected in `334dfdf` |
| F39 | medium | `incomplete()` was never called outside its test, so no query was ever `Partial` | fixed in `native-parity-next` `59f4bb9`, read: `pureCall` marks every recursive function whose body a call may see |
| F40 | **false proof through `refute`** (first filed as a false refutation only) | facts given to `r.always` in the body of a quantifier are lost for the bound variable | fixed in `6658018`, read: `thLost` refuses such a quantifier; the proper fix, `lane/solver` `72a23d5`, closes the facts and is cleared |
| F41 | **false proof** | the length of an array type is closed over all references, in the merged tree only | open: `raw_heap_slice.go` `heapArrayFacts` with `raw_th_fact.go`; see `MERGED.md` |
| F37 | medium | `wellFormed` clears the dependency map, and `relies` records only `unfolding` targets in a body | fixed in `1d663c5`, read: `uses` records every callee and opened predicate before the walk, on a run of its own, and `absFunctions` now sets `Dependencies` |
| F16 | low | tests of `smt` leave branching and rationals thin | branching fixed in `790b319`, read; I did not check the tests over Rat |

"Fixed" means that I read the change on `native-parity-next` at `7476fe9` or on the
lane named. The sections below describe each finding as it was found.

## F1. `Fresh` can return the same constant twice

`solver/logic/term.go`, `Builder.Fresh`, at `cc1a85f`: the name is
`"!" + hint + counter`, and `named` returns the existing term for a known name.
A hint that ends in a digit collides with a later one:

    b.Fresh("x1", IntSort())        // counter 1:  "!x11"
    ... nine other calls ...
    b.Fresh("x", IntSort())         // counter 11: "!x11", the same term

Hints come from program variables, so a function with `x` and `x1` can meet this.
Two unrelated unknowns are then equal, and `assert a == b` over them is proved.
With different sorts the builder only records an error.

Fix: put the counter first with a separator, `"!" + counter + ":" + hint`.
`sliceTerms.fresh` uses `hint#counter` and has no such case.

## F2. Two packages with one package clause share their proofs

`F/raw_package.go` names a function `CLAUSE.NAME`. `V/dependencies.go`,
`NewProver`, and `F/calls.go`, `validateCallDAG`, put functions in a map by name,
and a later one silently replaces an earlier one. `lower` lists the verified
package first and imports after it, so the import wins.

    // lib.gobra, the file that is verified
    package lib
    // ##(-I ./)
    import x "lib"

    ensures r == 2
    func f() (r int) { r = 1 }

    // lib/lib.gobra
    package lib

    ensures r == 1
    func f() (r int) { r = 1 }

Both entries of `p.Functions` are `lib.f`. `Prove("lib.f")` answers for the
import both times: proved, exit 0, although the verified `f` is wrong. The same
happens between two imports that share a clause, where a caller is unblocked by
the wrong callee.

Fix: name functions by directory, or refuse a program with a duplicate name in
`NewProver` and `validateCallDAG`. The second is worth having in any case.

## Review of `74df938`, the refused function

The fix is right for its bug. Outside functions of the verified package now
count in `ownTotal`, so `own == ownTotal` fails, and the statement forms that the
check skipped now refuse. Two remarks:

- `ofPackage` compares clause names, so it has the ambiguity of F2: a refuted
  import with the same clause is reported as an error of the verified package.
- It relies on every loader using `CLAUSE.NAME`. Today `LoadGobraPackage` never
  calls the single-file loaders, which name methods `TYPE.NAME`. If it ever does,
  a method would count as another package's and be left out of `ownTotal`: the
  same bug again. The planned fallback in `LOWERING.md` does exactly that. A
  boolean `Own` on `Function` and `OutsideFunction`, set by the loader, removes
  both.

The survey does not rely on this command's count. It counts the functions and
implementation proofs in the source itself, and a proof that lists fewer is
undecided.

## Review of `60ab695`, names that outlive a loop

The fix covers every way out of a loop:

| Way out | With an invariant | Without |
|---|---|---|
| condition false | `leave`, `within(outside)` | `leave`, `within(outside)` |
| `break` | the loop's own target, `leave` | the same |
| `break L` from an inner loop | the target found is the outer loop's own `leave`, so the inner names go too | the same |
| `continue`, end of the body | `end.within(head)` before the post statement | `end.within(s)` before the post statement |
| `continue L` from an inner loop | the outer loop's own `again` | the outer loop's own `post` |

`head` and `s` include the names of the init statement, which the post statement
needs. Blocks and both arms of `if` end their names as well. I found no second
case of the mistake in the jump executor.

`jumpState.with` is the other half of it: it writes one map and leaves an entry of
the same name in the others, so any future leak becomes a wrong value again.
Deleting the name from the other maps makes that impossible.

## F3. `Remove(l)` cannot decide which chunks to remove

`heap/RESOURCES.md` at `45b7c8e`, sections 3 and 4 rule 5, and `INTEGRATION.md`
section 3, "A write removes every chunk equal to `l`". Whether chunk `m` is at `l`
depends on the facts of the path. `Remove(l)` has no facts and returns a concrete
list, so it can only compare syntax. Then:

    package pkg

    requires acc(x, 1/2) && acc(y, 1/2)
    requires x == y
    func f(x *int, y *int) {
        *x = 1
        assert false
    }

The obligation `held(x) >= 1` holds. The write removes the chunk written `x`,
leaves the one written `y`, and adds `{x, 1, 1}`. Now `held(x)` is `3/2`, the fact
`held(x) <= 1` contradicts it, and `assert false` is proved. The rule on values
does the same with the old and new value.

Fix: removal is an update of every chunk, `amount(m) := Ite(m = l, 0, amount(m))`
for a write. For an exhale the share of each chunk is
`Ite(m = l, min(amount(m), still wanted), 0)`. A chunk may be dropped only when
its amount is the numeral 0. `assert false` belongs in `alias-sum-write` as a
second control.

The control `alias-charge-once` also needs a decision. RESOURCES.md section 13
lists `client` as refuted when `p == q`; its header and `manifest.json` say that it
proves. The table is stale. By my reading it verifies: `half` gives back what it
takes, and the half that the caller keeps preserves the value either way.

## F4. Loops without invariants are decided by running them

`F/raw_jump_exec.go`, `unrolled`. Upstream translates every loop to a Viper `while`
(`ControlEncoding.scala:65-81`), where the variables that the loop writes are
forgotten and only invariants are known. `docs/parity-loops/README.md` states
that rule from the pinned Silver sources. Native runs the loop instead:

    package pkg

    func f() {
        x := 0
        for i := 0; i < 3; i++ {
            x = x + 1
        }
        assert x == 3
    }

Native proves it. Upstream should report `assert_error:assertion_error` at the
assertion. The proof is true of the program, so this is not unsound, but it is not
Gobra's verdict, which is the goal of this effort.

`control/regressions/zero-trip-loop-assignment.gobra` and `zero-trip-loop-call.gobra`
expect `verified` for the same reason, and so does the generated oracle. Their
expectation is written by us, and the manifest notes that the earlier verifier
refuted the first. By upstream's rule the earlier answer was the matching one.

No file of the corpus that I found separates the two: where a loop has no
invariant and an assertion follows, both rules give the annotated answer. So the
survey will not show it. I recommend the upstream rule: treat a missing invariant
as `invariant true`.

## F5. `loopWrites` misses what it does not know

`F/raw_jump_exec.go`, `jumpWrites.statement` looks only at `x.Lhs[0]`, and every
statement it has no case for falls through to `return true` without a write. The
jump lane refuses such statements today. The shared executor will not:

    package pkg

    func f(n int) {
        a, b := 0, 0
        invariant 0 <= i
        for i := 0; i < n; i++ {
            a, b = 1, 1
        }
        assert b == 0
    }

`b` keeps its value over the loop and the assertion is proved. `INTEGRATION.md`
section 4 refuses an unknown `feStmt`, but this is an ordinary `*ast.AssignStmt`.
`switch`, `select`, `range`, writes through a captured variable and `x.f = v` are
the same case.

Fix: walk all of `Lhs`, refuse any other left side than a name, and make the
default case refuse instead of returning.

## F6. `with` ignores a value it does not know

`jumpState.with` has no default case. A lane handler that returns nil or a
`*logic.Term` for `x = e` leaves `x` with its old value, and a later assertion about
the old value is proved. It should stop the run. So should `value`, which ignores
the error of `kind` and assumes an integer.

## F7. Contradictory assumptions

`INTEGRATION.md` section 1 says that contradictory assumptions are never a proof
but checks entry conditions only. RESOURCES.md section 8 relies on that check
for contradictions that arise later, from `held(l) <= 1`. No such check exists.

- A path that contradicts itself is normal and upstream proves it, so a general
  refusal would break parity. The rule must be that every fact a lane adds is
  true in every execution, and F3 shows how one is not.
- `smt.Check` of `Assume` with `Prove: False` gives **Holds when the assumptions are
  contradictory**. Only `Counterexample` shows that an entry is possible.
  `Unknown` must leave the function undecided. The text should say this; the
  mapping "three answers to proved, counterexample and undecided" read literally
  gives the opposite for this one query.
- `Obligation` is to get a second form. A lane that fills one form while the prover
  reads the other sends an empty `Query`. It should be an error to have none or both.

## F8. Stores and keys

- `loop` refuses a loop with an invariant only if the state has a value or store
  on entry. A lane that makes its store on first use passes that check with no
  store, and the body can then create one. `leave(head...)` continues without it,
  which is safe only if a missing store means "nothing is held". That must be
  written down, or every lane's store must exist from the function's entry.
- `key()` must be made from `logic.Term.Key()` of every part, not from `ID()` or
  a pointer across builders, and must include snapshots for `old` and labels. A
  store whose key leaves out a snapshot makes `unrolled` end a path that would
  have gone on to a failure.
- Ending a path at a repeated state is sound otherwise. The second visit has the
  same state and more facts, so all it can do was explored from the first.

## F9. `solver/logic` at `cc1a85f`, the rest

Read completely: `sort.go`, `term.go`, `arith.go`, `boolean.go`, `collection.go`.
`value.go`, `replay.go` and `evalcoll.go` came later; see the review of `solver/smt`.

Found valid for all values:

- `Le` and `Lt`. On Int, dividing by the common factor and rounding is exact in
  both directions: `leaves + k <= 0` becomes `leaves + ceil(k) <= 0`, and the flipped
  form becomes `not (leaves + floor(k) + 1 <= 0)`. On Rat the strictness is swapped
  exactly when the sign is.
- `apart` answers "different" only if the common factor does not divide the
  constant, and "equal" only without leaves.
- `Ite`, also on Bool; `And`, `Or`, `Iff`; `Get` and `IsSome` of `Some`.
- `Eq` and `Distinct` on collections decide only pointer equality and otherwise
  build an atom, so `{a, b}` and `{b, a}` stay open, as they must.
- `Forall` over a constant body, since every sort has a value.
- Nested quantifiers over one name. A name has one sort, the inner one binds, and
  `free` drops it there. There is no substitution in this package. The code
  that instantiates must stop at an inner quantifier that binds the same name,
  and must only use closed terms.
- `Key`. Each field is delimited, sorts and names are quoted, and constants,
  variables and applications have different operations. Formulas that differ only
  in the name of a bound variable have different keys, which is only incomplete.

To fix, none of them a wrong simplification:

- `Distinct(t)` with one operand returns True without looking at it, also for nil,
  an invalid term or one of another builder.
- `Func` with a second signature records an error and returns the first function;
  terms built from it look valid. So `Check` must refuse whenever `b.Err()` is set,
  not only when it meets an invalid term.
- `free` ignores triggers. With `y` only in a trigger, `Closed()` says true.

## F10. Recursion in `unrolled`

Each round is a nested call, up to `maxJumpSteps` 20 000, and `r.steps` is counted
in `block` only for a list that is not empty. Nested loops with empty bodies,
such as four levels of `for i := 0; i < 10000; i++ {}`, are not counted at all
and end in a stack overflow. That is a crash, not a wrong answer. Following F4
removes it.

## F11. Import lookup

Upstream takes the first include directory in which the path exists, and a package
is every `.gobra` and `.go` file in it (`PackageResolver.scala:188-198`). Native
takes the first that has a `.gobra` file and reads only those. A `.go` file with a
duplicate or a contract is missed. It should be refused.

## F12. Two readings of `xs[a:b]`

Upstream drops first: `xs[a:b]` is `take(drop(xs, a), b - a)`
(`Desugar.scala:2886-2891`). `collections/OPERATIONS.md` at `e492551` says so under
"Sequence facts the ground files need", but its operation table says
`take(xs, b)` and then `drop(., a)`, and `solver/API.md:133` tells consumers to
build `SeqDrop(SeqTake(s, b), a)`. The two differ when `a < 0`, since both clamp:

    ghost
    requires len(xs) == 3
    func f(ghost xs seq[int]) {
        assert len(xs[-1:2]) == 2
    }

Upstream takes 3 items after dropping none, so the length is 3 and the assertion
fails. The table proves it. Using both forms in one proof is worse: they
contradict each other, and anything follows. The corpus has `[-100:100]`, which does
not show the difference. Fix: use upstream's form in both documents.

At `305963e` the collections lane has written the table's form in code. Upstream's is
`SeqTake(SeqDrop(s, a), b - a)`; with only one bound, one operation, as now.

## F13. A call inside an expression writes nothing, as `loopWrites` sees it

`F/raw_jump_exec.go`, `jumpWrites.statement` at `7476fe9`. It asks the lowering what an
`ExprStmt` may write, because a closure can assign a captured variable. The same
call as the right side of an assignment, in a declaration, or in the condition of
an `if` or `for` is not asked about; only the left side counts:

    func f(n int) {
        x := 0
        c := func() (r int) { x = 1; return 0 }
        y := 0
        for i := 0; i < n; i++ {
            y = c()
        }
        assert x == 0
    }

`x` keeps its value over the loop. Closures are refused today. Fix: with a lowering
set, look for a `CallExpr` in every expression of the loop, its condition and post
statement included, and treat it as the `ExprStmt` case does.

## F14. The shared path can overrule a refusal that protects a proof

`F/raw_package.go`, `orShared` at `7476fe9`. Any error of `L.lower` goes to
`sharedPackage`, and its answer replaces the refusal. For "I do not know this
construct" that is the purpose. But "two packages named lib define f", the fix of
F2, is raised in `lower` too. A shared path that names functions the same way
brings F2 back. The refusals of F11 are lost in the same way. `sharedPackage` is nil today.

Fix: make `NewProver` and `validateCallDAG` refuse a duplicate name themselves. Both
still keep the last one silently. Then no path can skip the check.

## Review of `solver/smt` at `b2c8bb9`

Read completely: `smt.go`, `closure.go`, `simplex.go`, `model.go`, and in
`solver/logic` `value.go`, `replay.go`, `evalcoll.go`. **I found no input for which
`Check` answers Holds wrongly.** That is a reading, not a proof, and nothing has run.

`Holds` has one source: the SAT solver says UNSAT. So it is right if every clause
is valid, and the clauses are of three kinds.

- **Structure.** The clauses for And and Or define the literal in both directions,
  also for the negated form used for Or. Not shares the literal of its operand.
- **Lemmas.** For Ite the two cases, for Eq on numbers the two orders. Each is valid
  alone, also after the constructors simplify it. Branching and `agree` assert
  nothing: they only register an atom, `x <= floor(v)` or an equality, and the SAT
  solver chooses its value. `not (x <= n)` is read as `x >= n + 1`, exact on Int.
- **Learned clauses.** They negate a set of literals, so they are valid if that set is
  contradictory, whatever the candidate was.

What I checked for the learned clauses:

- *Closure.* The path in the forest between two nodes never changes once they are
  joined, except in direction, so the explanation of a congruence uses only
  older edges and the recursion is well founded. `used` skips an edge only after its
  reason was recorded. A stale entry in `table` contains a root that no longer
  exists, so it is never found. A clause is empty only if the equality needs no
  literal, that is, if it is valid.
- *Distinct numerals* are not a conflict of the closure; the arithmetic finds them,
  because equal class members give it `k <= 0` for a positive `k`.
- *Bounds.* Dividing by a negative factor swaps upper and lower and the sign of the
  infinitesimal together. The negation of a strict comparison is not strict, and
  the other way round. Int bounds are tightened by 1 instead.
- *Simplex.* A conflict names the violated bound and the blocking bound of every
  variable in its row, which is a Farkas certificate. Non-basic variables are put
  within their bounds before the loop and stay there. Rows survive between
  candidates; bounds and their reasons do not.
- *Exits.* Every limit, a cancelled context, an error in the middle of a pivot, an
  unsupported term, a builder error and a model that does not replay give Unknown.
  The SAT wrapper checks the context after the search, so a stopped one is an error.

**Replay matters for Holds in one place.** The entry condition asks for a
counterexample to `false`, and a wrong model there would let contradictory
assumptions through. I found replay exact: keys separate the values of a sort, bag
counts and clamping follow the definitions, arrays over finite keys other than Bool
are refused, and a quantifier is true only over a complete range.

**`loops.go` and the bridge** at `7476fe9` are right. Only `Holds` maps to UNSAT, and the entry
needs a model. A condition with no form or two is undecided. The negated goal is
taken out before `Prove` is set, and the meaning of every named quotient or term
joins the query. `sliceNot` and `sliceQuery` know the term forms.

What stays trusted without a check: the UNSAT answers of gini, which come without a
certificate.

## Review of the collection lemmas, `1532a93`

Read completely: `define.go`, `demand.go`, and the changes to `smt.go` and
`closure.go`; in `model.go` the parts that build values, which replay checks. **I found no
invalid lemma.** Every new clause is asserted by one of these, and each is true in
every interpretation for some value of its fresh constants:

- *Definitions.* Length, item, membership, count and size of each operation, with
  clamping at both ends. Items are stated only within the range, except for a
  literal, where the index is a numeral of it. `SeqDrop` shifts by what was really
  dropped. The counts of `take` and `drop` add up because both clamp alike.
- *Sizes.* `|a u b| + |a n b| = |a| + |b|` for sets, the plain sum for multisets, and
  `|a - b| + |a n b| = |a|` for both. Literals count equal elements once for sets and
  each time for multisets.
- *Witnesses.* A fresh constant occurs in one lemma, `t or fact`, and such an element or
  position exists whenever `t` is false. For dictionaries, only keys in both count.
- *Demand.* What the candidate suggests is only registered, or asserted under the
  condition it relies on, such as `len(s) = n ==> ..`.
- Unspecified accesses are functions of the values of their operands, no more. A
  missing key in a smaller dictionary is not related to the larger one.

The cases the integrator asked for, for each family:

| | Empty | Negative or out of range | Repeated elements | Nested or Boolean elements |
|---|---|---|---|---|
| length | literal 0; `seq[a..b]` with `b <= a` is 0 | `take` and `drop` cut at `0` and at the length; an update outside leaves it | counts each | sort not used |
| item | the range condition is false, so nothing is said | same; an update outside changes no item | by position | equality is extensional, on Bool an equivalence |
| membership | an empty disjunction, false | an empty range has no member; `take`, `drop` only imply | one disjunct each | same |
| count | an empty sum, 0 | an update outside gains 0, and the unspecified old item is not used | a literal adds 1 for each | same |
| size | 0; a larger size needs a witness that is present | not applicable | equal ones once in sets, each time in multisets | same |
| equality | two empty ones: no witness is possible, so equal | the position must be in both | sets do not see them, multisets do | the witness has the element's sort, and every sort has a value |
| option | `none` differs from every `some`, also `some(none)` | `get(none)` is a value about which nothing is said | not applicable | injective at each level |
| dictionary | no keys | a missing key says nothing about the value | the later put wins | same |

`model.go` cannot cause a wrong Holds. It chooses what to register and builds the
model, which replay then checks. `buildSeq` needs a length that is integral and not
negative, and has it: branching comes first, and `0 <= len` is asserted when a
sequence is registered.

I read the names of the cases in `collection_test.go`, not the reference evaluator in it.

## Review of the quantifiers, `3ab3e80`, `790b319`, `6736570`

Read: `quantify.go`, `replace.go`, the changes to `smt.go`, `model.go` and `demand.go`, and
`forall`, `rangeGuards`, `domain` in `replay.go`. **No wrong Holds and no unconfirmed
counterexample found.** The four questions:

- *Capture.* `Replace` accepts closed terms only, so there is nothing to capture. An
  inner quantifier keeps the variables that it binds, in its triggers too, and gets a
  memo of its own.
- *Instances with open terms.* Terms of the candidate are closed: a quantifier is
  registered without its body. The one way to an open term is a trigger that contains a
  quantifier itself. `Replace` then refuses the term and the builder has an error, or a
  variable is left in the instance and acts as an unknown constant. The instance is
  valid for every value of it, so neither gives a wrong Holds (F24).
- *The witness.* `q or not body[fresh]`, one new constant for each variable, once for
  each quantifier. If `q` is false, such values exist. A quantifier inside an instance is
  another term and gets its own.
- *Counterexamples.* Replay calls a quantifier true only after the body was true for every
  value of a complete range: both of Bool, or integers between bounds outside which the
  body is true. A bound that mentions a variable not yet chosen is not used. An empty
  range gives true, rightly. Everything else is an error, and the answer Unknown.

`Min` is `Ite(Le(x, y), x, y)`, valid for all values.

## F24. Matching

`instantiate` accepts a match if it has as many entries as the quantifier has variables.
It should ask for each variable, and `matchTerm` should not go into a quantifier. A
builder error from a replacement also stays: every later query of that function is
Unknown. That loses proofs only.

## F15. Holds is told by two nils

`smt.go`, `Check`: `err == nil && m == nil` is Holds. No path gives this wrongly today.
But any later function that forgets an error and returns `nil, nil` becomes a proof.
Collections and quantifiers will add many such paths. `solve` should return the
verdict itself, with Unknown as its zero value, set to Holds only at
`case solver.UNSAT`.

## F16. Tests that would catch an error in the arithmetic

- "parity by branching", `2x = 2y + 1`, does not branch: `Eq` folds it to false
  when it is built. `0 <= x, 0 <= y, 2x + 3y = 1` does need a branch.
- The random comparison with every interpretation has integers and one function
  only. Strict bounds over Rat, `ToRat` and uninterpreted sorts, on which permissions rest,
  are covered by a few single cases. The same comparison over amounts from
  `0, 1/4, .., 1`, stated as a disjunction, would cover them.

## F17. `return` in a loop reads its operands after the frame came back

`F/raw_jump_exec.go` at `d49f688`. `loop` wraps `returns` as
`t.returns(ret, r.framed(frame, end))`, and `done` evaluates `ret.Results` in the state
it is given. So the operands are read with the frame, which the body must not
reach:

    requires acc(x)
    ensures acc(x)
    func f(x *int) (r int) {
        for true {
            return *x
        }
    }

The loop has no invariant, so its body holds nothing. Upstream assigns the results
first and jumps afterwards (`Desugar.scala`, `assignReturns`;
`ControlEncoding.scala:41-43`), so the read is inside the loop and fails for lack of
permission. Native proves it. The proof is true of the program; the verdict is not
Gobra's.

Fix: evaluate the operands in the `ReturnStmt` case, in `s`, and hand the values to
`returns` instead of the statement.

A difference to decide at the same time: `assignReturns` assigns one result after the
other. As I read it, `return b, a` with results named `a, b` reads the new `a` for the
second. Native reads both before, as Go does. I found no fixture that shows it.

## Review of `d49f688`, the rest

- **One frame per loop left.** Each loop wraps every outer target once with its own
  frame, and its own target with nothing but `leave`. A jump out of `n` loops goes
  through `n` wrappers, innermost first. What follows a loop runs with the
  targets it had before the loop, so nothing is wrapped twice.
- **`continue L`.** The inner frame is added once, on the way to the outer loop's own
  `again`. That one adds no frame: the invariants are taken from what the outer body
  holds alone. Correct.
- **The body and the frame.** The head starts from `empty()` of each store, the
  condition, measure and invariants are read there, and what the body stores for a
  lane that has no frame is kept. The only way to the frame is F17.
- **Forgetting.** Results are forgotten if a return with operands is in the loop, also
  one in a nested loop. Values of other types get a fresh one.
- The facts about the state before the loop stay known in the body. That is right
  as long as they speak about old values, which the fresh ones replace.

## F18. A `switch` cannot be described by `jumpTarget`

An unlabelled `break` in a `switch` leaves the switch, and `continue` goes on to the
loop around it. A target with `breaks` and without `continues` is taken for both:
`BranchStmt` calls the nil `continues`, and the wrapper in `loop` hides that it is
nil. Fix: skip a target whose own function is nil for the jump at hand, and wrap
each of the two only if it is set.

`jumpWrites` has the same gap. Every `break` ends the path there, so code after a
`switch` whose cases all break would count as unreachable, and what it writes would
not be forgotten. **That would be a false proof.** The `writes` of the lowering must
say that the end of a `switch` is reachable if any case breaks out of it.

## F19. Chunks that hold nothing take part in the facts

`F/raw_heap_store.go` at `8529c41`. `Facts` equates the values of two chunks at one
location if `held(l) > 0`, the sum over all chunks, not if each chunk holds something.
`Write` and `Exhale` keep a chunk with amount 0 as long as it has a value. So:

    requires acc(x) && *x == 1
    func f(x *int) {
        *x = 2
        g(x)          // requires acc(y), ensures acc(y)
        assert false
    }

After the write there is `{x, 0, v}` with `v == 1` and `{x, 1, 2}`. The next `Facts`
says `v == 2`, since `held(x)` is 1. Everything after it is proved. A loop's `add` does
the same. `Value` has the second half of the mistake: it returns the first chunk
written at `l`, which after a write is the old one, so `assert *x == 1` is proved.

`e14c5f2` states the fact on the two chunks' own amounts and skips chunks with amount
0. That is right, also for an open amount such as `Ite(m = l, 0, a)`.

## Review of the heap store at `e14c5f2`

Read: `raw_heap_amount.go`, and all of `raw_heap_store.go`. `Read` is sound but,
as the integrator said, incomplete; I did not judge its verdicts there.

`Read` at `8684f83` is right. It makes one new constant `v` and gives, for each chunk
that may be at `l`, `same && 0 < amount ==> v == value`. Each is true in every
execution, because two chunks that both hold something at `l` have equal values. No
chunk is preferred, so the order of the list does not matter. Every chunk now has a
value. The caller must record the goal before it adds the facts.

- *Aliasing.* `Held`, `Exhale`, `Write` ask term equality of each chunk with `l`, so
  the facts decide. Syntax decides only a different field name (F22).
- *Part of a location.* `Exhale` goes through the chunks once. Each gives
  `min(own, still wanted)`. If no amount is negative, what is wanted never goes below
  0, no chunk does, and the shares add up to the demand exactly when the goal holds. The
  rest keeps its value, as in Viper.
- *Open amounts* are compared by the solver only. `numeral` decides nothing else.
- *Write* leaves exactly 1 at `l` under any aliasing.
- *Facts.* `held <= 1`, not nil, equal values: each true in every execution if no
  amount is negative. *add* appends the lists and states the facts for the sum.

## F20. Two duties of the caller that are only comments

- `NonNegative` is a separate function, and `Inhale` and `Exhale` do not mention it in
  their results. Everything above rests on it. One forgotten call gives
  permission away: `exhale acc(x, p)` with `p == -1/2` adds one half. Fix: let both return the
  goals to record, in order, so that ignoring them is visible.
- `HeapWildcardPart` returns `0 < c < h`. If `h` can be 0 this is a contradiction, and
  what follows is proved. It may be assumed only after `0 < held(l)` was recorded and
  is known on the path. The function should say so, or return that goal as well.

## F21. `return b, a` on the shared path

`assignedBefore` answers nil if a lowering is set and leaves the refusal to the shared
checker. `feCheck.returns` at `68526b8` checks types only. So with results `a, b`

    ensures a == old_b && b == old_a

for `a, b = x, y; return b, a` is proved there, and upstream gives `b` the new `a`. Fix: the
same check over `feWalk`, in `returns` or in the flow lane's handler.

## F22. A field pointer and a plain pointer to one cell

`HeapStore.same` is false if the field names differ. `p.val` is `{p, "val"}` and `*x` is
`{x, ""}`, also when `x` is `&p.val`:

    requires acc(&p.val)
    func f(p *cell) { set(&p.val) }

    requires acc(x)
    func set(x *int) { *x = 1 }

As the store stands, `held` of the demand is 0 and `f` is refuted, although it is
right. I found no way to a false proof from it: the store never assumes that two cells
differ. Fix: one form for each cell, for example a reference `field(p, "val")` that
`*x` can equal, or refuse a file that takes the address of a field.

## F23. A bare `decreases` in a cycle: withdrawn

The integrator is right. `TerminationEncoding.scala` ends every tuple with a constant,
`NonItfMethodMeasure()`, or `ItfMethodMeasure()` for the interface method that Gobra
makes up. So no tuple is empty, and `createExp` compares

- bare with bare: the constant with itself, which is not smaller: fails;
- bare with `n`, either way: elements of different types: fails;
- `n` with `n, m`, `n` being equal: an int with the constant: fails.

`flow/SEMANTICS.md` says this. One exception that it does not name: the constant of an
implementation is smaller than that of an interface (`termDomainWFOrder`), so a bare
interface method may call a bare implementation. That matters once `lane/abstraction`
checks measures of interface methods.

## Review of `flow/SEMANTICS.md`

Compared with upstream: returns, assignments of both kinds, `switch` and its `break`,
the termination check at calls, `defer`, and the empty case of `range`. They are as
described, F23 aside. The rule for recursion is sound: a cycle is decided as a whole,
and `ensures false` on a function that never returns is right. Pure functions are
refused without a checked measure; a crude text search finds about 11 active files with
such a function, which stay undecided. I did not check maps, `outline`,
global variables or the table of import errors.

Two `defer` on one line run in source order upstream, because the order goes by line
(`DeferEncoding.scala`, `order`). Refuse them.

## Review of cycles, `6776bcb`

Read: `prove`, `cycle` and `proveCycle` in `V/dependencies.go`, `validateCallDAG`,
`CycleRule`. **No path proves part of a cycle.**

- `cycle(name)` is everything that `name` reaches and that reaches `name`: the largest
  cycle, so one inside it, or one that shares a function with it, is included.
- `proved` is written in two places. `proveCycle` writes all members together, after
  every body and every function called outside the cycle is proved. The ordinary
  path writes one function after all its callees are proved, so a member of a cycle
  gets there only if another was proved first, and none can be.
- A cycle with a member that lacks the rule, or whose name is used twice, gives an
  empty list. The ordinary path then meets an active function and answers unknown.
- The order of questions does not matter: failures are not stored, and a stored proof
  is of a whole cycle. A callee outside cannot reach back in, so the new
  `active` map there does not lose a cycle, and the recursion ends.
- The early returns before the cycle is looked at only give refutations.
- `validateCallDAG` looks only at the two ends of the closing call, so it admits
  `f -> g -> h -> f` if only `g` lacks the rule. The prover refuses that one.

`V/raw_review_cycle_test.go` compares every graph of three functions with a rule
computed from the graph alone. It has not been compiled or run.

## F25. `CycleRule` is a promise

It says that the function is not pure, that its obligations use only contracts, and
that measures are checked. Nothing tests it. A loader that sets it on every function
lets a pure one justify itself. `cycle` can refuse what it can see: a member with
`RawPureBoolean`, `HasInlinePureCalls`, `Opaque` or `EntryUniversals`. The loader must
also put into `Dependencies` what is called in contracts, and for a call through an interface
or a closure the proofs that the implementation keeps the contract. A cycle
through a missing dependency is not seen as one.

## F26. The element facts need a length that nil does not have

`INTEGRATION.md` section 3 at `73ea167`, compared with upstream:

| Fact | Upstream | Verdict |
|---|---|---|
| `rev_T_f(field_T_f(p)) == p` | `SharedStructComponentImpl.scala`, `injective`: for all `x`, no condition | true |
| `field_T_f(nil) == nil` | `StructEncoding.scala:283`: every field of the default struct is the default of its type, and nil is that struct (`PointerEncoding.scala:56`) | true, together with the first |
| two fields may be equal | no axiom says otherwise | true |
| `first`, `second` of `elem(a, i)` if `0 <= i < len(a)` | `ArraysImpl.scala`, the same condition | true for upstream's `len` only |

Upstream's `len` is a function of the reference. For a pointer to an array it is `N`
**or the pointer is nil, and nil has length 1** (`SharedArrayComponentImpl.scala`,
`arrayNil` and `emb`). Every element of nil is nil. The text gives neither, and both
easy readings are wrong:

- With `N` for `len` and without `elem(nil, i) == nil`, `requires acc(&p[0])` does not give
  `p != nil`. Upstream proves it, native would refute it.
- With `N` and with that fact, nil has `second(nil) == 0` and `second(nil) == 1`. So
  `p != nil` is proved from nothing:

      func f(p *[2]int) {
          q := &p[0]
          r := &p[1]
          assert p != nil     // proved; upstream refutes it
      }

The right facts: `elem(nil, i) == nil` for every `i`, and if `a != nil && 0 <= i < N`,
`first(elem(a, i)) == a` and `second(elem(a, i)) == i`.

Slices are not mentioned. `a` must not be the slice: `s[1:][0]` and `s[1]` are one
cell, so `first` would give two different slices for it, which contradicts itself.
Upstream has `loc(sarray(s), soffset(s) + i)` (`SlicesImpl.scala:405-409`), with the length
of the array below. The text should say that `a` is that array.

Two cells whose values have different sorts are never one cell: upstream has a field of
its own for each sort. `m = l` should be false for them, not an equation.

`cb62c0d` states the first two points this way, and names fields by index, as upstream does.
All facts of the new text are true in every execution, and together they have a model.
What it does not say yet is the last point: what `m = l` means for two sorts.

## F27. `boolKey` is gone

`feLowered.changed` calls `boolKey`, which `cbf63be` removed with the state keys. The
package does not compile. Do not bring the old one back: it left out the term of a
`term` condition, so two different conditions would count as unchanged and
`old(b)` would read the new value of a Boolean parameter. Compare the terms too, or
refuse unless both are linear.

## F28. Invalid without a message

The front end has three ways to say no: an error, a refusal, and `valid[..] = false` or
the type `feInvalid`. The third is meant to follow an error elsewhere. Nothing checks
that there was one, and `loadSharedPackage` looks at the first two only. One case where
there is none, once `stmt:=` has a rule:

    func f() {
        _, _ = 1
    }

`stmt` gives both `_` the type `feInvalid`, since one value has not two parts, and returns
false. No error, no refusal. Upstream reports `type_error` (`StmtTyping.scala:67`,
`multiAssignableTo`). A handler of any lane that returns `feInvalid` without a report is
the same case; `guarded` catches nil only.

It is no proof today: the executor refuses the statement, and `value` refuses an
expression with a bad type (`2eac438`). A lane that lowers several assignments removes the
first of these. Fix, at the end of `feCheckFile`: if there is no error and no refusal, but
some type in `types` is bad or some entry of `valid` is false, refuse the file.

## F29. `Members` is a promise

At `9d0e2c3` `program` refuses a predicate, an interface or an implementation proof unless a
lane has registered the word. A registered lane may still return no function for one,
and the file is then proved without it. `program` should count: each such member
must be named by a function that the lane returned, or the file is refused. The
survey finds this for predicates and proofs, not for interface contracts.

## Review of the front end's path, `cd10231`

Read: `raw_fe_load.go`, `raw_fe_lower.go`, `raw_fe_check.go`, `raw_fe_walk.go`,
`raw_fe_control.go`, `raw_fe_ghost.go`, `raw_fe_names.go`, `raw_fe_constant.go`, `feChildren` and
`feWalk`. Not read: the parser, the lexer beyond its keywords, `raw_fe_types.go` again.

1. *Can a construct be passed over?* Not without a trace, F28 aside. `feAdmit` refuses
   every node without a key, and `feWalk` names a node that it does not know. Clauses,
   measures, triggers and `Extra` are visited. The dispatchers end in a refusal. A form or
   statement with an `Extra` that the core does not know is refused. Separation
   refuses an expression or statement that was not read. Not visited: labels, struct tags,
   the name in `range .. with`; `len(x...)` loses its dots. None can carry a proof.
2. *Can legal code get a type error?* I found no case where native reports one and upstream
   does not. In three, both do, and Go is more liberal: a constant that is a float, or a
   string constant made from a named one (`ExprTyping.scala:1158-1171`); `:=` twice in one
   `if .. else if` chain, which is one scope (`Ast.scala:261`); a condition of a named Boolean type
   is decided by the same assignability rule. A division by zero in a constant is refused.
3. *Can `program` leave a member out?* Not at `cd10231`: `feAdmit` refuses every member that is
   no function, type or constant; global variables, imports, methods and functions without a
   body are refused, and one refused function refuses the file. A file of types and
   constants alone gives no function, and the command says undecided. Later: F29.
4. *One error for each line* is right. All errors here are `type_error`, and one annotation
   accepts every error with its id on its line. It would be wrong for two different ids on
   one line, so the comparison needs the id as soon as another one is reported here.

A refusal outranks errors, as it must: with a refused construct the list of errors may be
incomplete. Literals, arithmetic and assignment have no rule at `cd10231`. They come with
`lane/types`, so no file with a number can be decided before that is merged.

## F30. An unread name is not noticed

`separate` refuses every expression without a type, "that the checker did not read",
except an `*ast.Ident`. That exception is meant for field names, labels and
declarations. Since `62b88cd` a lane may type a literal or a selector by itself (`Literal`,
`Select`). If its handler forgets an operand that is a plain name, nothing says so:

    ghost
    func f() {
        s := seq[int]{y}      // y is not declared
    }

A handler that does not type `y` gives no error where upstream has `type_error`.
`uniqueLocals` does not see it either: it looks at names with a type. The lowering
refuses `y` only if it asks for its value.

Fix: accept a name without a type only if `uses` has it, or if it is where a name is no
expression: the key of a struct literal, `Sel` of a selector, a label.

## The front end's path at `2fa7c12`

Read again: everything that changed since `cd10231`. The answers above stand, with F29
and F30 added. On the new hooks:

- They run at fixed places, after what they need, and a panic in one refuses the file.
  `Literal` and `Select` come before the core's own rules, so a lane can overrule those.
- A call of a predicate without a rule ends in a refusal. `acc(x, _)` types only
  the second operand as a wildcard.
- `feAssignable` calls `implemented`, which records that a proof is needed. Upstream does
  the same in the same relation (`Implements.scala`, `implements`), so the set is right if
  the lane skips nil and the empty interface, as upstream does.
- `F29`: `program` now accepts a predicate as soon as any lane has registered the word.

`raw_fe_test.go` needs literals, `+` and `:=`. No lane has registered them at `2fa7c12`, so
the tests over `own/legal.gobra` and its neighbours fail there and can pass only after
`lane/types` is merged. The 86 files said to be upstream's are, by git blob id.

## Review of products and division, `c5cf8be`

Read completely, except the tests. **No wrong Holds found.**

- `Mul` multiplies out exactly. Beyond the bound it keeps the sums as factors. A product of
  embedded integers and the embedding of their product are one term.
- Division truncates, and the remainder has the sign of the dividend. Both sides of zero
  and both signs of the divisor are covered; for 0 both lemmas apply and give 0. With
  divisor zero nothing is said, except that equal operands give equal results.
- The facts about a wrong product are valid for all values: zero, squares, and the sign
  of `(x-a)*(y-c)` in the four quadrants. The present values only choose `a` and `c`.
- Replacing a factor has its equation as premise. On Int it divides by 1 or -1 only.

Compared with `IntEncoding.scala:200-270`. `goIntDiv` is `l / r` for `0 <= l` and
`-((-l) / r)` otherwise; `goIntMod` is `l % r` if `0 <= l` or that is 0, and `l % r - |r|`
otherwise. Viper's own `/` and `%` leave a remainder from 0 to `|r| - 1`. In all four
combinations of signs this is truncation, as `TruncDiv` and `TruncMod` have it:

| `l`, `r` | 7, 2 | -7, 2 | 7, -2 | -7, -2 |
|---|---|---|---|---|
| quotient, remainder | 3, 1 | -3, -1 | -3, 1 | 3, -1 |

A divisor of 0: every lemma starts with `r = 0 or`, so none of them says anything, and replay
takes the value from a table by operands. There is no contradiction. Upstream requires
`r != 0` at each use, so the lane that lowers a division must record that goal first.

## Review of inferred triggers, `51b8de1` and `7e841c8`

Read completely, except the tests. **No wrong Holds found.** Triggers and `solutions` only
choose which closed terms are put in for the variables. Each instance is `not q or
body[terms]`, valid for every choice. `complete` asks for each variable of the quantifier,
and a pattern no longer matches into a quantifier, which settles F24. An instance that is
skipped because the candidate satisfies it can cost a proof or a round. It cannot give a
false counterexample, since replay still has to confirm the model.

`complete` has no check of the context. With several unbounded variables it can run past
the time limit before the instance limit stops it. That is a delay, not a wrong answer.

## Review of `packageVerdict`, `0d0b0f1`

The rule is right for a package without functions: no error, nothing refused, and the
loader's word. Two remarks:

- `NoFunction` says nothing about a package that has functions. One proved function
  beside an unchecked predicate gives proved, unless the loader refuses: F29 again.
- The survey reads neither `NoFunction` nor the verdict's reason. It counts from the text what
  needs a proof and, if the list of functions is empty, also the types, constants
  and imports, which must all be in `members`.

## F32. Constants out of range are proved about

Upstream checks each integer expression that is constant against the type of its place
(`ExprTyping.scala:731-746`), as Go does. The package lane calculates with unbounded
numbers and never looks:

    package p
    const c int = 99999999999999999999
    func f() {
        assert c > 0
        x := 999999999 * 999999999 * 999999999
        assert x > 0
    }

Upstream reports `type_error` at both. Native proves the file, exit 0. The package lane
is asked first, so the shared checker, which has the bounds, never sees it.

The rule: a constant expression that is a literal or an operation, not a name, must fit
the type that its place gives it. That is the declared type of a constant or variable, the
type of the variable assigned to, the parameter or the result, and `int` for `:=`. A constant without a
type may be of any size. The simplest safe step: refuse a package in which any
constant value that is calculated is outside 64 bits.

## Review of `lane/flow`, `ba195da`

Read: `raw_flow_recursion.go`, `raw_flow_members.go`, `raw_flow_imports.go`,
`raw_flow_rewrite.go`, `raw_flow_forms.go`, the changes to `raw_package.go` and
`raw_package_exec.go`, and `raw_package_check.go` in part. F32 is the only way I found to a
wrong proof, and it is older than this lane.

Against the list below:

- *A cycle is proved as a whole.* `CycleRule` is set in one place, for every function that
  the package lane lowers. That is right, because each promise holds for all of them:
  `pure` is refused by the scanner; a call uses the callee's contract only; `ends` checks the
  measure before `requires`, at every call.
- *`ends`.* No measure at the caller: nothing is promised. None at the callee: fails.
  Callee outside the cycle: it has a measure, enough. Inside: smaller, and the old one not
  negative, with the caller's measure read at entry. `reaches` looks at the code, also where no path
  runs, so it can only be stricter than `Dependencies`. A refused function in a cycle
  refuses all of it (`flowSettle`).
- *Loops* in a function with `decreases` need a measure.
- *`NoFunction`* is set if the package declares no function and nothing of it or its imports
  was refused. `link` refuses every declaration that is no function, constant or
  import, and `lower` refuses a constant without a known value, so nothing is left unchecked.
  `members` names every constant and import.
- *Rewriting.* Calls run first, from left to right; a call behind `&&` or `||`, in a
  loop condition or after an initializer is refused. Values that read a variable assigned
  before them are refused, so Gobra's order and Go's agree. A `break` in a `switch` is refused. Names
  made up here cannot occur in a source.
- *Unknown statements* are typed once more after the rewriting and refused.
- *Import errors* follow `Parser.scala` and `Info.scala` as the table in `SEMANTICS.md` says.

`flowSharedFunction` has no caller yet. `raw_flow_shared.go` needs a second look when it
gets one, `same` in particular: a new node that inherits a type it does not have would be believed.

## Review of `refute`, `r.define`, `r.always` and `query`

At `native-parity-next` `717a940`, compared with `RefutePlugin.scala`. **No fact joins a
query where it does not hold, as long as the two callers' rules below are kept.**

- *refute.* The plugin puts the assert on a path of its own that ends in `inhale false`,
  and the statement succeeds if that assert fails at least once in the method.
  `proveRefutes` does the same: one point with a counterexample is enough, none or no
  path is an error, an open point is undecided. The points are left out of the ordinary list, and the
  state after the statement is the one before it. A failure for lack of permission counts, a
  failed precondition of a function in the assertion does not: both as the plugin has it,
  which looks at `AssertFailed` only.
- *`r.define(c, facts)`.* The facts join every query that mentions `c`, also on other paths.
  They must therefore be satisfiable by some `c` **for all values of everything
  else**. `0 < c && c < h` is wrong, since it says `0 < h` on every path that sees `c`.
  `0 < h ==> 0 < c && c < h` is right. The function cannot check this; its comment should say it.
- *`r.always(facts)`.* Joined to every query with a term, the entry condition included,
  also to points recorded before. So a fact that a path relies on would be believed
  everywhere. The comment says so.
- *`query`.* The definitions of what a definition mentions are followed. The negated goal is taken out
  at its own position, before anything that was appended.

Nobody calls `define` or `always` yet, so each lane's calls need this look again.

## F33. Generated proofs

`uncovered` goes through the nodes of the file. An implementation proof that Gobra generates because of
`var i I = T{}` has no node. If the abstraction lane forgets one, nothing notices. The
set that `feInterface.implemented` records should be asked for in the same way.

## Handed to `lane/review-typing`

Read before the split, not in `TYPING.md` yet as far as I know:

- F31. Upstream gives the value of `var x = 5` no context (`ExprTyping.scala:972`), so `x`
  has type `integer`. `var x = 5; var y int8 = x` and `var x = 9223372036854775808` are
  accepted there and errors here; `x & 1` is an error there and accepted here.
- `raw_ty_expr.go`: `lc, _ = feConstInt(..)` assigns one value to two variables and does not
  compile. `tyIndex`, `tySlice` and `tyLen` read `u.Kind` of nil for a call with two results, `f()[0]`,
  which is a crash.
- `tyNew` and `tyAddress` give an actual pointer always. Upstream gives a ghost pointer
  in ghost code and for a ghost location (`ExprTyping.scala:834-836`, `:863`), so
  `ghost var p gpointer[int] = new(int)` is a type error here only.
- `tySelection` answers `feUnknown` for every method, without a refusal. A file with a method call
  is then refused as unexplained.
- `raw_coll_typing.go`: `return nil, c.refuse(..)` uses a result that `refuse` does not have.
  `collLit` refuses mixed keys, which upstream allows for sequences, and reports at
  the element, not at the literal. `collDictLit` misses "key appears twice". `collAppend`
  gives the left type, not the merged one.

## Review of `raw_coll_lower.go`, `4ae60ed` and `17ce4ed`

Read completely. Each operation builds the term that `OPERATIONS.md` and upstream give:
literals with gaps, ranges, membership, multiplicity, the four unordered operations, `++`,
slices in upstream's order, conversions, `len`, zero and fresh values. Values that the
executor holds go through `intTerm` and `boolTerm`, and an integer result gets a name that is
defined as the term, which holds on every path. A badly sorted term stops the run. Apart
from F34 I found no way to a wrong proof.

**F34. A lookup in a dictionary is not checked.** The comment says that Gobra leaves an
absent key unspecified. It does not: `MathematicalMapEncoding.scala` lowers `d[k]` to Viper's
`MapLookup`, whose condition is `k in domain(d)` (`Expressions.scala:298` in Silver). So

    ghost
    func f(ghost d dict[int]int) {
        x := d[1]
    }

should be `assignment_error:map_key_not_contained` upstream and is proved here.
`maps/math-maps-fail1.gobra:16` has the error at an assert. Fix:
`r.defined(s, SetHas(DictKeys(base), idx), "map_key_not_contained", at)` before the value.
An update needs no such check: `MapUpdate` has no condition.

**F35.** `collConvertTerm` calls itself with a new `feForm` for `seq(o)`. The checker never saw that
node, so `collChecked` gives nil, `collOf(nil)` is nil, and `.Elem` of it is a nil pointer. Nothing
above recovers. Take the element type from the operand, `collOf(collChecked(r, f.Args[0])).Elem`.

**F36.**

- `defined`, `check` and `unsupported` take a `token.Position`; the file passes `token.Pos`
  throughout, so it does not compile. `r.at(..)` is meant.
- `collUpdateValue` begins with `!collArgs(f, -1)`. `collArgs` compares the length with
  -1, so this is always true and no `xs[i := v]` is ever lowered.
- `xs[-1]` with a constant index: the condition is false at once, `defined` answers
  not ok, the handler returns nil, and `r.set` refuses the function. The recorded point is
  lost with it, so `seq-index-fail4`, `7` and `9` stay undecided instead of refuted. Go on with
  the unspecified value after a failed `defined`. The point that failed comes first and
  decides.
- `seq[int]{1000000000: 1}` makes a slice of that many terms. Refuse a gap above
  a bound, such as the solver's `Limits.Elements`.

## What the flow lane must show before review can pass it

It has no code yet. These are the cases in which "proved" would claim too much.

Recursion. `validateCallDAG` refuses it today, and `Prover` answers unknown.

- The functions of one cycle are proved together: each body against the contracts
  of the others. None may be stored in `Prover.proved` until all are proved.
  Otherwise the first is remembered as proved although the second then fails.
- A function with `decreases` needs the measure checked at every call in the cycle,
  and a call of a function without a measure is a termination error. Without
  that check it must be refused, not proved.
- Without `decreases` the proof says only "if it returns". The report should say so.
- A pure function in a cycle is an axiom for its callers.
  `ensures false pure func f() int { return f() }` justifies itself. It needs a checked
  measure, or it is refused. Upstream does not demand one in its tests, so refusing
  costs agreement on such files; that is the integrator's choice.

Packages without functions. Of the 1182 files, 89 declare none at the top level: 40
expect type or parser errors, 48 expect success, and
`features/predicates/predicates_ill_formed1.gobra` expects
`predicate_not_well_defined`. So these files are not empty:

- a predicate body must be well defined; the contract of an interface method too;
- implementation proofs, also generated ones, as in `interfaces/embeddedInterfaces5`;
- types and constants: cycles, duplicates, and imports that do not resolve;
- an initializer of a global variable, `initEnsures`, `importRequires`, invariants.

Each member that is checked must be in the report's `functions` with its status, and
each that is not must make the package undecided. The survey demands this for
predicates and implementation proofs, by its own count.

## Other lane commits read

- `lane/frontend` up to `b554e09`: `LOWERING.md`, `raw_fe_ast.go`, `raw_fe_lex.go`.
  F5, F6 and F8 are what its executor hooks need first. No finding of its own.
- `lane/abstraction` up to `f50c0b7`: `SEMANTICS.md` and the start of
  `controls/predicates.gobra`. No finding.
- `lane/frontend` `4793865`, `raw_fe_types.go`, partly: `feMergeType` and
  `feAssignableAll` follow `TypeMerging.scala` and `Assignability.scala` in the parts
  I compared. The registry was read later, the parser was not.
- `lane/inventory`: read only its note on `tour/Test1.gobra`, which was counted as an
  agreement at `3be3e69` although three of its functions had been refused.
- **Not reviewed**: the lane hooks of `46e58d9` beyond what F13 and F14 name, the
  collections handlers except the slice, and heap after `45b7c8e` except F3.

## Answers to the heap lane's requests (`76f583c`)

- A bare `postcondition_error` accepts every reason, in any place: an annotation
  without a second part compares only the first part of the id
  (`COMPARISON.md`, Matching). The lane should report the full id,
  `postcondition_error:permission_error`.
- `min` needs nothing new in the solver: `Ite(Le(x, y), x, y)`.
- A plain read through nil: I cannot confirm the id. No fixture annotates one and
  Gobra was not run.

F34 to F36 hold at `lane/collections` `c25bb54`: the merge with `lane/heap`
changes only `r.at` positions in `raw_coll_lower.go`; the three fixes are
unchanged there. (Checked again at the integrator's request.)

## Review of `lane/frontend` `raw_fe_call.go`, with `c516b3b`

Read at `072255d` in full, then the `ends` and `demandsOnly` change in
`c516b3b` (`lane/frontend`). No false proof found.

- A visible pure body is safe only because the checker refuses any pure
  body that is not a single `return` of a pure expression
  (`raw_fe_check.go`, "the body of a pure function is a single return");
  `pureCall`'s scan for the last top-level return would otherwise ignore
  branches. The checker reports it and marks the function invalid, so such
  a file is not proved.
- `ends` now compares tuples over their common length and then the
  constant Gobra appends to each, as in `DecreasesCheck.scala` (compare
  F23): if every common element is equal, no element is smaller, the goal
  stays false, and the call records a termination obligation that fails.
  A callee that cannot reach the caller needs no decrease; its own proof
  must still show its measure bounded below at its recursive calls.
- `demandsOnly` drops, for each `requires` clause at a call, the points
  whose reason is a contract's definedness (`contract_not_well_formed:`)
  or the `requires` of a pure function called inside the clause at another
  position. The clause's own point and its permission points keep the
  reason `package call precondition` at the call's position and stay. This
  is sound only while `contract()` runs for every callee a call can reach
  and its points count in that callee's proof: the dropped points must be
  proved there, once, with arbitrary parameters. For a clause like
  `requires xs[i] == 0` with no guarding clause before it, `contract()`
  cannot prove `0 <= i < len(xs)` either, so the callee is unproved and no
  caller can use it: parity is lost on such contracts, no proof is gained.
  The same condition covers the older truncation of all points recorded
  while `ensures` is inhaled in `call`. Item 4 of this review (F33) is
  where that condition is checked.
- Arguments are evaluated in the caller's state in `bound`, each result
  checked against the parameter's form (`feSameForm`), and a call that
  forwards results or is variadic is refused. Results take the callee's
  facts and stores but the caller's variables, which is right while no
  lane lets a call write a caller variable except through a location.

## Collections F34 to F36 checked (`6c05908`, `855fdae`)

Read in `lane/collections` at `7565b8d`. F34: `collDictIndexValue` records
`SetHas(DictKeys(d), k)` as `map_key_not_contained` through `r.defined`
before building `DictGet`. The returned state is discarded by the value
handler, which is safe here because `defined` is `check`, and `check`
records the point on the run; only the assumption after it is lost, and the
value term does not need it. F35: `collOptionToSeq` takes the element sort
from the operand's checked type and builds
`Ite(!IsSome(o), Seq(), Seq(Get(o)))`; no unchecked `feForm` is made. F36:
positions go through `r.at`, `collUpdateValue` accepts 3, 5, ... arguments,
a failed index bound continues with the unspecified value and the recorded
point deciding, and a sequence literal longer than `1<<16` is refused. One
stale comment remains at the head of `raw_coll_lower.go`, which still says
a dictionary lookup carries no check; the code and `OPERATIONS.md` now say
the opposite. That is the collections lane's to tidy, it changes no verdict.

F37 is fixed in `lane/abstraction` `1d663c5`, read. `wellFormed` now
refuses a run that already has dependencies and first calls `uses`, which
walks the body before it is evaluated and records every declared function
it calls and every predicate it opens; `absFunctions` copies the run's
dependencies into the `(predicate P)` function, which it did not do before.
The two controls (`predicate-cycle.gobra`, `predicate-callee.gobra`) are
the inputs above and one whose body rests on a function that breaks its
contract. Two ways out that I checked: a call through an interface records
the interface method's name, which is no function's name, so the body
check is undecided ("missing proof definition") rather than justified;
and a call of a closure in a body records nothing, but the walk either
refuses it or treats the closure as a func-typed parameter whose contract
is assumed, as upstream assumes it. A predicate instance in a body is not
recorded, rightly: gaining the instance uses none of its body.

## F33 and the `contract()` condition, checked at `201dc3b`

The integrator's condition for `demandsOnly` (see the `raw_fe_call.go`
review) holds today. In `raw_fe_load.go` at `lane/frontend` `201dc3b`,
`program` lowers every `*ast.FuncDecl` of the file through
`lowerDeclared`, which runs `contract()` on a fresh run first, states its
points in `finish`, and, for a function with a body, puts those
obligations in front of the body's (`slices.Concat(contract, ...)`),
merging the dependencies of both runs. That covers methods (lowered with
their receiver as first parameter) and functions without a body, whose
whole proof is the contract check. A function called only from a
contract is itself declared, so it is lowered the same way, and a pure
call made while a contract is evaluated records the callee in that run's
dependencies, which `lowerDeclared` merges. Imported functions are not
covered: `loadSharedPackage` still refuses a package with imports, so
the condition is empty there. It must be asked again when imports are
admitted: a caller may only drop a callee's contract points if that
callee's contract check is part of some proof that is counted.

F33 itself is still open. `program` asks lanes only for the functions
their `Functions` hooks return; the abstraction lane returns predicate
bodies (`absFunctions`) and nothing else. `absRun.generated`, which
lowers a generated implementation proof, has no caller at
`lane/abstraction`'s head, and `uncovered` asks only about nodes of the
file: `feInterface` needs recorded by `demand()` when a type is assigned
to an interface (for example `var i I = T{}`) are compared in `absLast`
only with written proofs, and a need that could be generated passes
silently. No verdict is lost today, because the shared executor still
refuses every file with an interface (`program` needs the member
"interface", which no lane registers). The moment a lane registers it,
`program` must ask for one generated proof per recorded need, or F33 is
a way to "proved" with an implementation proof never checked.

## Pure functions that read memory (`6db2ed5`) and `nil` (`4ccd037`)

Read on `lane/frontend`. No false proof found in either.

`6db2ed5` rewrites every amount in a pure function's `requires` to a
wildcard, for the function and for its callers (`readOnlyContracts`,
before any lowering; an amount not certainly positive refuses the file).
That is the right shape for read access, and it removes the
`acc(p) && acc(q)` distinctness a caller with `p == q` could not show.
At a call, a permission clause is exhaled in a side state whose stores
are threaded from clause to clause, so the combined demand is checked
against what the caller holds, and `demandsOnly` keeps the permission
point; the caller's own state is never charged, so a later write
(`*p = 4` in the lane's `pure_heap.gobra`) is still allowed. The body of
a visible pure function is read in the bound state of the call, whose
stores are the caller's at that moment, so its value is recomputed from
current memory at each call. A pure function that reads and has no
visible body (or is opaque and not revealed) is refused, so no abstract
value can be kept over a write to what it might read. A read-only amount
reaches no other place: `preserves` on a pure function is already
refused, and the wildcard chunk a pure function holds in its own
contract check can frame reads in its single-return body and nothing
else. One parity note: a permission clause of a shape `readOnly` does
not know, and an amount that is not a positive constant, refuse the
whole file, where upstream accepts more amount expressions.

`4ccd037` gives a bare `nil` the zero of the type of its place, following
`nilType` in `resolution/Enclosing.scala`, and refuses a nil in a place
that list does not give a type (upstream falls back to `*bool` there, so
this loses parity, never soundness). The walk reaches contracts too,
because `feWalk` visits the clauses of every node, so
`requires p != nil` is typed. A nil under `old`, `before`, `unfolding` or
`asserting` takes the type of the whole; a nil branch of `?:` takes the
type of the conditional; comparisons type each side by the other. The
lowering intercepts a nil before lane dispatch and `fits` asks for exact
sameness with the recorded place type, so a nil cannot stand for a type
nobody named.

## Interface values and calls (`lane/abstraction`, read at `6abb2ec`)

What exists today is the typing and the proof side; values and calls in
user code are not lowered yet, and the shared executor still refuses a
file with an interface, so nothing below gives a proof today.

- An interface type is built from its own and embedded members;
  embeddings that cycle are reported, a member provided twice through
  embeddings is reported, a redeclared embedded method is reported, and
  each method's contract is checked in the scope of the interface with
  its members as names (`absInterfaceBodies`). A predicate of an
  interface gets a declaration whose counterpart on a type is resolved
  at `unbox`; without a counterpart the instance is refused.
- Assigning a type to an interface goes through `implemented`, which
  records the need that F33 is about, and `missing`, which compares
  signatures only. That is the checker's side: a wrong acceptance here
  is a type error upstream, and today the file is refused later anyway.
- The only interface value in the executor is `absBoxed`, made in a
  generated proof for its own receiver. It refuses to be made fresh in
  a loop, since another dynamic type could stand there. There is no
  boxing of a concrete value in user code yet.
- A call through an interface, once lowered, will go through
  `feLowered.call` with the interface method's entity, which exhales
  the interface's `requires` and inhales its `ensures` and never the
  implementation's: that matches the lane's `SEMANTICS.md`.

**F38. A call through an interface has no nil check.** Upstream checks
`i != nil` first and reports `precondition_error:receiver_is_nil_error`
at the call. No lane records such a point: `raw_fe_call.go` has no nil
case, and the heap lane's receiver handling is about locations. It is
unreachable while `program` refuses the member "interface", but the
check must land with the call lowering, not after it: without it, a
method called on a nil interface would be proved from the interface's
`ensures` alone.

## Partly known functions (`994a223`, `r.incomplete`, `Partial`)

The mechanism is right; the marking does not happen. In `r.query` the
meanings of every name in the facts and the negated goal are appended
to the formulas before `Partial` is computed, and `leavesOut` walks each
formula's term and its arguments recursively, so a marked function is
seen directly, inside a conjunction, and through the definition of a
name (the three cases of `TestIncompleteFunctionsMarkTheirQueries`).
Nothing can enter later: `thExpand` in the solver expands instances of
terms already in the query and makes no new function symbols, and the
linear path is taken only when no formula has a term, where a function
cannot occur. `decideCondition` in `loops.go` is the one place that
decides, and there a partial query that is not UNSAT becomes unknown
for the entry, for an obligation and for a refute alike. Every
`TermQuery` built in production comes from `r.query`, which sets the
flag; the older slice executor's queries cannot mention a function of
the builder at all.

**F39. Nobody marks a function incomplete.** `r.incomplete` is called
only in its own test; `git log -S` over every branch finds no other
caller. So `r.partial` is always empty and the guard above never fires.
That is harmless today only because a recursive pure function is still
refused at its call. Whoever puts such a body in once, as the commit
message describes, must call `r.incomplete` with the builder's name of
that function in the same change, or a solution resting on it will be
taken for a refutation, a successful refute, or a possible entry,
exactly what `994a223` set out to prevent. The duty belongs next to the
refusal it replaces in `pureCall`, and a test with a real recursive
pure function, not only the test's own marking, is what would show it.

## Review of `lane/abstraction` at `44400ea`

Read: `raw_abs_fold.go`, `raw_abs_store.go`, `raw_abs_state.go`,
`raw_abs_proof.go`, `raw_abs_lower.go`, and `SEMANTICS.md`. This replaces the
earlier note under "Other lane commits read".

No false proof found in the parts below; they follow the lane's own
`SEMANTICS.md`, which I checked against the fold/unfold rules there:

- Amounts in a body are scaled by the instance amount (`absWalk.move`),
  turned into `Ite(guard, amount, 0)` under a guard, and facts under a guard
  become implications, so `&&`, `==>` and `?:` in a body do not split the
  path or gain both branches' permissions unconditionally.
- `take` gives from each chunk `Ite(same, min(chunk, left), 0)`; `gain`
  states that two positive chunks of one instance have equal snapshots;
  `snapshot` invents a fresh snapshot only with the implication to each
  chunk that may be the instance. Amounts stay symbolic terms throughout.
- `fold` exhales the body in the parameter scope and gains the instance with
  the walk's snapshot; `unfold` takes the instance first, then inhales the
  body; `unfolding` ties the fresh value to the opened value only under the
  `held` condition. `opened` refuses a non-positive or abstract instance.
- `asserting` ignores the `ok` of its inner exhale, which is sound only
  because the core `check` records each exhale's goal as a point that the
  solver must still prove (`raw_jump_exec.go:438-457` at this commit); the
  facts it copies back are guarded by the amounts that were taken.
- The generated implementation proof (`generated`) exhales the method's
  `requires` under the interface's, inhales the method's `ensures`, then
  exhales the interface's, with `old` at the start, in that order.
- `assume` of an access only learns that it is held and gains no permission,
  and several accesses in one `assume` are refused. That loses proofs
  upstream gives (parity), it cannot invent one.

**F37. A predicate body may use a pure function that no dependency names.**
`wellFormed` (`raw_abs_fold.go`) swaps `a.deps` for an empty map for the
duration of the body check, and `relies` walks a body only for `unfolding`
targets. So if a body mentions a pure call, the `(predicate P)` function
records no dependency on that function:

    predicate P(x *int) { acc(x) && f(x) > 0 }
    pure func f(x *int) int
      requires acc(x, 1/2)
      ensures  unfolding P(x) in result > 0   // the shape a cycle takes
      { return *x }

Here `f` depends on `(predicate P)` through its `unfolding`, but
`(predicate P)` does not depend on `f`, so `proveCycle` sees a path, not a
cycle, and the two can justify each other in the order `f`, then `P`. The
package count alone does not save this: both functions are proved, each by
the other's unchecked assumption. Fix: do not clear `deps` in `wellFormed`
(record what the body uses, as `generated` does), or extend the walk in
`relies` to pure calls in the body and record them on `(predicate P)`.
A body that reads a location before its `acc` is caught only as far as the
heap lane's read gates on permission; that read is `raw_heap_lower.go`'s
`defined` check, reviewed with the heap lane, not here.

Two smaller notes. An abstract predicate (no body) makes no `Function` in
`absFunctions`; whether the checker counts that member as covered is the
checker's `uncovered` (F29), not this lane. `absLabels.add` keeps the later
state of a label a loop passed again, which matches `old` at a label inside
a loop only while the label store itself is never set aside by the loop
rule; I found no input where the kept state is one the path has not passed.

## Review of `lane/abstraction` at `d0dd4b1`, for the merge into `phase2`

Read: `raw_abs_call.go`, `raw_abs_value.go`, the changes since `6abb2ec` to the other
`raw_abs_*.go`, and their use by `raw_fe_call.go` and `raw_fe_lower.go` in `phase2` at
`2dde317`. By reading only: nothing was compiled or run.

**Mergeable. I found no false proof.** Take the lane's own files only (`raw_abs_*.go`,
`raw_abs_fixture_test.go`, `docs/parity-lanes/abstraction`), as was done for the heap.
A merge of the branch (tried with `git merge-tree` against `75139b4`) has 15 conflicts, all in files of
other lanes that `phase2` has newer. A textual comparison of declarations shows that every function
and hook of other lanes that `raw_abs_*.go` names has the same signature in `2dde317`, and
that no top-level name is declared twice. That is no type check.

**Two hooks are not connected.** `raw_abs_lower.go` and `raw_abs_value.go` do not
register `Through: absThrough` or a `Several` entry for `assert type` with
`absRun.safeAssertion`. `phase2` has both fields. Until they are set, `bound` refuses
every call through an interface, and `v, ok := x.(T)` has no handler. So the merge
alone decides no file with such a call; it is safe with or without them.

F38 and F33, in the code:

- *Nil check (F38).* `absThrough` records `receiver_is_nil_error` before the
  parameters are bound, so before any `requires`, as upstream's extra first
  precondition does. `demandsOnly` cannot drop it: `call` counts its points later.
  A receiver that is a struct or a pointer with an embedded interface would pass the
  check as a value that is not nil; the checker refuses such a selection, and `bound`
  tests `promoted` before `Through`.
- *Proofs (F33).* `implemented` is the one way by which the checker accepts a type for
  an interface, and it records the need. `absProofs` makes a proof for each and looks
  again at the end; `demanded` stops at a conversion without a record; `uncovered`
  wants a check for every written `implements` and every contract in an interface. A
  call depends on the contract and on all proofs for that method.
- *One interface as another.* No proof exists upstream. It is allowed only if both have
  the same declaration of the method; otherwise the file is refused. Two literals with
  equal signatures and two contracts set `alike`, which refuses the file as well.
- *Cycles.* A proof has `CycleRule` and uses contracts only, so a method that calls
  itself through the interface counts only when the whole cycle is proved. The check
  of a contract has no `CycleRule` and stays undecided in a cycle. A call of a method
  with a measure is refused.
- *Predicates of interfaces* are not recorded for the executor, so each use refuses the
  file. Two interfaces with a `mem` each cannot share an instance.
- *Values.* `get(put(x)) = x`, the dynamic type of `put(x)`, and `put(get(i)) = i` where
  `i` has the type: true in every execution. Different heads have different numbers.
  `x.(interface{})` is proved for nil too, as in upstream (`behavioralSubtype(a, empty)`
  is an axiom), though Go panics.

Conditions for later, not for this merge:

- Before `"interface"` is added to `flowImportable`: heads are numbered in
  `feCheck.data`, which each package has for itself. Two checkers in one run would give
  one head two numbers, and with that a contradiction, which proves everything.
- `absHead` names a type without its package. That is right only while `distinctTypes`
  refuses one name in two packages, and while local types are refused.

**F40. Facts about a bound variable do not get into its quantifier** (false refutation).
`thBound` gives the variable a constant, and `thClose` puts a variable in its place in
the body. A fact that `r.always` got while the body was read still names the constant.
So the solver knows it of a constant that the closed quantifier does not mention, and
not of the values in the quantifier. A failing input, once the abstraction lane is merged:

    func f(i interface{}) {
      assert forall n int :: i == n ==> typeOf(i) == type[int]
    }

Upstream has the type of a boxed value from an axiom and should prove this. Here
nothing is known of the dynamic type of `put(n)`, so a solution is reported as a
failure. No proof of an
assertion can come from it, since facts are only missing; but a `refute` succeeds on such a
solution, so that one is proved wrongly. (I had missed this; review-2 found it as P15.) `phase2` has the
same gap for references: `raw_heap_lower.go` gives `r.always` the facts of a place,
also of one that depends on a bound variable. Fix in `raw_th_quantifier.go` (`thClose`):
close each fact that was added since the mark and names a bound constant over the same
variables, and give that to `r.always`; or refuse the quantifier.

## Review of the lowering of struct and array values, `lane/types` at `9aaacab`

Read: `raw_ty_lower.go` (the same as at `616d3b3`) and `raw_ty_lower_value.go`, with their
use by `raw_fe_lower.go`, `raw_jump_exec.go` and the heap lane. By reading only: nothing
was compiled or run. The typing side belongs to the typing review.

**CLEARED at `9aaacab`**, to be taken together with the heap lane's T54 commit
(`46d2e1c`): `p == q` outside a struct is the heap's `bin:==:pointer`, and it is that commit
that refuses it for a type of size zero.

- *Copies.* No value is changed in place. `tyWith` clones the parts, `put` makes new
  columns, `tyBuilt` clones the columns of an inner array. One zero value may stand in many
  elements, which is harmless for the same reason.
- *An update of a part.* The variable gets a new value and other variables keep theirs. A
  loop that writes `x.f` or `a[i]` forgets all of `x` or `a` (`assignedVariable` follows
  structs and arrays to the name), and `fresh` states the lengths of all arrays again.
- *Order and number of parts.* `tyLeaves`, `tyFlat` and `tyBuilt` use one order. A literal
  refuses an unknown field, one given twice, an index outside the array, and an element
  after a key where Gobra and Go count differently.
- *Equality.* As `structEqual`: `==` leaves ghost fields out unless the struct is a ghost
  struct, and inside one everything counts; `===` looks at all. Elements of arrays are
  compared by `===` upstream; where that differs from Go it is refused, as is a blank field.
  An embedded field is a field like any other. T54 agrees with `isZeroSize`; `x == x` for
  such pointers is true upstream and refused here.
- *Bounds.* `0 <= i`, then `i < n`, each at the index, with the site of the statement or
  clause. A bound is left out only if the same condition is a fact of the path.
- *Integers.* Only `int` has a value here, which Gobra does not bound. A sized integer has
  no zero, no arbitrary value and no leaf, so each type with one is refused.
- *Length 0.* No columns or empty ones; every index fails the second bound; two such
  arrays are equal.
- *Memory.* A place that `c.shared` finds goes to the handler of `mem:sel` or `mem:index`,
  and the run stops if there is none. The heap refuses to read a whole struct or array, so
  no reference can pass for a struct value. A field behind an embedded pointer is refused.
- *Terms.* `tyPacked` gives its facts to `r.always`. Under a quantifier they would be lost
  (F40), which `6658018` now refuses.

Two notes, neither blocking. `tyReplaced` does not hand on that the indices were in range,
so the next statement asks again; that costs queries, not verdicts. That an index out of
range in `a[i] = v` is `assignment_error:seq_index_...` rests on Silicon checking the bounds
of `SeqUpdate`. Gobra does make a `SeqUpdate`, but Silicon's source is not here. Of the
`array-index-fail` files, 5 to 8 have no such write, and the text of 1 to 4 is not in the
tree, so that is not confirmed. A wrong id would be a lost verdict, not a false proof.

## F39 and F40 checked (`59f4bb9`, `6658018`)

**F39 CLOSED at `59f4bb9`.** `pureCall` is the one place that puts the body of a pure
function in. The paths of a recursive one:

- *Its body may be seen* (`result != nil`): `r.incomplete(name)` comes before the choice
  between putting it in and leaving it out. So it is marked when the body is put in once,
  at the call inside that body (`within`), and while the function itself is checked
  (`itself`). `name` is the name of the term, also for a function without parameters, where
  it is a constant; `leavesOut` looks for both.
- *`opaque` without `reveal`*: not marked, and rightly. Gobra does not have the body
  either, so a solution is a real one. A `reveal` in the same run marks the name for all
  queries, which can only lose verdicts.
- *Refused before that point*: recursion that `inductive` does not accept, also through
  another function; a function without a body in a cycle; one that reads memory; a method
  of an interface.
- *Under a quantifier*: `thSolve` gives the bare term only where nothing else is known of
  it, and otherwise the quantifier is refused. The term keeps its name, and `leavesOut`
  looks into quantifiers.
- *Each run* has its own marks and its own terms, and makes both in the same call.

The mark also counts for the entry. A function whose `requires` mentions such a function is
therefore undecided unless it contradicts itself. That is a loss of verdicts, not an error.

**F40 CLOSED at `6658018`.** `thLost` looks at each fact that `r.always` gained since the
mark and refuses the quantifier if it names a constant made since then, bound or not. That
is before the closed term is made, and covers the triggers as well.

## Review of `lane/abstraction` at `334dfdf`, the two hooks

Read: the change of `raw_abs_*` since `d0dd4b1`, and `bound`, `call`, `ends`,
`callStatement` and `severalStatement` as they use it. By reading only: nothing was
compiled or run. The flow lane reads this commit as well.

**CLEARED at `334dfdf`.** `Through` and `Several` for `assert type` are connected.

- *All proofs.* The checker types every function before any is lowered, and it is only then
  that `implemented` and `demand` record a use; no code of the lowering calls them, nor
  `feAssignable` with an interface. So `absPairs` is the same at the first call as at
  `absProofs`, wherever the conversion stands. If a rule of lowering ever records a use,
  a function lowered before it would lack that dependency, and the second look in
  `absProofs` would not see it; `demanded` stops only conversions without a record.
- *An embedded interface.* Its method is the same entity in both interfaces, so `p.want == n`
  finds the types used as either one, and the contract is checked once. A call through an
  interface embedded in a struct is refused by the checker.
- *The receiver* is evaluated in `s`, as the arguments are. An expression has no effect
  here: a call that is not pure inside one stops the run. One that may have no value stops
  it too, since `call` clears the site first.
- *`absThis`* is in the state of the callee only. The caller gets facts and stores back, and
  no variables. No parameter can have that name.
- *The nil check* is recorded in `bound`, before the measure and every `requires`. On
  a receiver that is nil the path ends there. No argument can report before it, as one that
  may fail refuses the file.
- *`v, ok := x.(T)`.* The operand is evaluated once, before `v` is set, so `v, ok := v.(T)`
  reads the old one. For nil and a `T` that is no interface, `ok` is false and `v` is zero.
  For `interface{}`, `ok` is true and `v` is the operand, also for nil: upstream asserts
  that `behavioralSubtype` holds, which is an axiom there, and Go differs. Other
  interfaces are refused, as is a `T` whose values are no integer, Boolean or pointer.
- *Channels.* A built-in method of a channel has no receiver either; the new test of the
  kind keeps it out of these rules.

## Facts about bound variables closed into the quantifier, `lane/solver` `d89634f..72a23d5`

Read: the whole change with its tests, the files of `solver/logic` and `solver/smt` that it
rests on, and every caller of `r.always` and `r.define` in `native-parity-next` at `70170b3`,
which has lanes that `72a23d5` does not. By reading only: nothing was compiled or run.

**CLEARED at `72a23d5`.** It may replace `thLost`. `git merge-tree` with `70170b3` gives no
conflict, and the six files are there as they were before this change.

*Is a closed fact ever stronger than the open one?* No.

- A handler states a fact for a constant of which it knows only the type, so it has to hold for
  every value of the type. I checked each: `rev(field(p)) == p` and nil to nil; `first` and
  `second` of an element, with `a != nil`, `0 <= i` and `i < length` inside the fact; the type
  and the content of a boxed value; `put(get(i)) == i` under the type test; `comparable`; the
  parts of a packed struct. None uses a guard of the body, and all together have a model.
- What `Fresh` says of the variable by `s.knowing` is the premise, with the parts that it is
  linked to. A part about other variables only is left out, which is right, as every type
  has a value. No `Fresh` hook uses `r.define` or `r.always`.
- A constant made in the body is replaced by what it names, also inside what it names. Without a
  definition the quantifier is refused.

*Does each fact that `thLost` refused end closed or refused?* Yes. `thCloseFacts` goes through
all of `r.valid` by the same test, after the triggers were evaluated and with what the hook in
`thBound` added. `r.always` drops a fact only if the same term is there already.
`s.knowing` in a body reaches the obligations only, where the constant is an arbitrary value.
Those obligations lose the open fact and get the closed one. If no trigger matches there, the
replay still asks for the closed fact, so the result is undecided and not a refutation.

*Nested quantifiers.* An inner one leaves the constant of the outer one alone, and the outer one
closes the fact again. The level is above every level in the names inside, so a variable that
`thFact` moved out does not meet a new one, and `Abstract` and `Forall` report a capture or a
double name as an error. Terms are shared only if their structure is the same, names and
sorts included, so two that become one mean the same.

*`thExpand`.* `r.define` takes constants of `Fresh` only, and for those only an equation is
solved now, with factor 1 or -1 and without the constant on the other side: one value. The
names of `sliceTerms` have four kinds of definition: `termInt` and the choice name one value;
a division, and an `unfolding` or a call with more than the equation, are refused.

*The solver.*

- `Holds`: the only new clause is `not q or body[values]`, valid for any values.
- `Counterexample`: still only after `Replay` has found every assumption true and the goal
  false. It evaluates everything itself and trusts neither `correct` nor `Failing`. An instance
  that was not tried cannot be missed: a quantifier is true there only if its body is true
  at each value of a finite domain, or true with its variables unbound. In the second case
  each read of a variable is an error, and only a deciding operand of `and` or `or` gets past one.
- An inner quantifier with an unbound outer variable drops the guards that name it, which
  widens the range or leaves it undecided. Only closed terms are remembered.
- `correct` adds each instance once and counts it, so the search ends by a limit, as `Unknown`.

Notes, none blocking:

- If a `Fresh` hook ever states a type bound by `r.define`, it is lost for the variable, in the
  body and in the premise, and the closed fact would be too strong. `thBound` should refuse a constant
  that has an entry in `r.meaning`. Today none has.
- `Model.Failing` says that it returns none if the quantifier is true. It also returns none if a
  recorded witness made it false. `correct` asks only for quantifiers that the candidate has as
  true, which have no witness, so nothing depends on it; the comment should say so.
- The controls in `quant_facts.gobra` cover elements and boxed values, but no field `&p.f` of a pointer
  that is quantified over.

## Products, quotients and matches with permissions, `lane/solver` `72a23d5..c9afb78`

Read: the lane's own commits `19007db`, `2ad90ce`, `91026b9` and `c9afb78` with their tests and controls, `solver/smt/product.go`
whole, `absWalk` as the match uses it, and `IntEncoding.scala` and `AdtEncoding.scala`. By reading only: nothing was compiled or
run. The type-inferring script finds the same 13 errors as in `fd4f47c` and none in the new files.

**CLEARED at `c9afb78`.** It does not touch F41, which stays open in the merged tree.

*Lemmas.* Each is valid for all values, with its conditions in the clause.

- `compareProducts`: `x <= y` and `0 <= z` give `x*z <= y*z`; `z <= 0` the reverse. For integers with `x < y` it is
  `x*z + z <= y*z`, or `y*z <= x*z + z` for `z <= 0`, both right at `z == 0`. For rationals the strict form asks for `z != 0`.
- `defineQuotient`: nothing is said for a divisor 0. Otherwise the remainder has the sign of the dividend and is smaller than the
  divisor in magnitude, for all four signs. That is truncation, as in Go, and also what `goIntDiv` and `goIntMod` compute, in code and in
  specifications alike.
- `tangent`, `units` and `replaceFactors` were there before and are right.

*Lowering.* A divisor that is no known number other than 0 has its obligation at each use, under what `&&`, `||`, `==>` and `?:` know there.
In a quantifier it is for an arbitrary value. It is not dropped at a call, except with the clause that the callee's own
check covers. The fact is not assumed afterwards, which is only weaker. `thPolynomial` puts in only names that are defined by an
equation. Products have no bound, as `int` has none in Gobra without `--overflow`; sized integers are refused.

*`sat`.* `Replay` multiplies and divides itself, so a wrong product cannot confirm a counterexample. New lemmas count against the
limits on rounds, terms and clauses, and those end as `Unknown`.

*`--disableNL`.* Every path still refuses the option. Condition for the day it is passed on: the product is then an uninterpreted
function, and the replay believes it. A failed `assert` is what Gobra reports too, but it must not be shown as a real
counterexample, so `r.incomplete` should name those functions, or the outcome a kind of its own.

*Match with permissions.* As upstream's chain of conditions:

- Each case counts under its pattern and the negation of all cases before it; the default under the negation of all. So two cases never
  give the same amount. `case _` counts as the default wherever it stands, as `ParseTreeTranslator.scala:606` has it.
- The variables of a pattern exist in their case only; facts and stores go on.
- Without a default, that some case fits is demanded (`match_error`) on both sides. In a `refute` that refuses the function.
- Conditions and values of an exhale are read in the state before it. A match in a predicate, or inside a case, is refused.

*`2ad90ce`* refuses a quantifier over a constant with an entry in `r.meaning`: my first note of `72a23d5`, done.

Not confirmed: the id of a divisor that may be 0. The code says `precondition_error` without a reason. No false proof can come from it.

## Fixtures

The 18 files under `reference/` in `lane/heap` and `lane/abstraction` are byte for
byte upstream's, by git blob id. Their controls are their own files and say so.
