# Review of the proof side, second reader

Everything here is from reading. Nothing was compiled or run, so each program is a
prediction to be confirmed after the hold. No test was written yet. "False proof" means native
would answer proved where Gobra reports an error. `U` is
`upstream/gobra-d2c5af5/src/main/scala/viper/gobra`, `F` is `internal/nativegobra/front`.
Line numbers of `F/raw_heap_*` are those of `39ba65b`, unless a commit is named. This branch has
`39ba65b` and `ae43bf0` merged; the later commits named below were read as differences, not merged.

| | Severity | Where | State |
|---|---|---|---|
| P1 | **false proof** | heap: `acc(p)` of a struct without fields or an array of length 0 makes a cell | fixed in `c0159ff`, read |
| P2 | wrong refutation, and **false proof** through `refute` | heap: a struct or an array in memory is one opaque cell | fixed in `c0159ff`, read |
| P3 | wrong error id | heap: a store reads its operands before it sets the site | fixed in `c0159ff`, read |
| P4 | build | heap: `token.Pos` and `token.Position` mixed in three places | fixed in `c0159ff`, read |
| P5 | wrong error id | heap: a negative amount at an exhale is reported as `permission_error` | fixed in `c0159ff`, read |
| P6 | **false proof** | flow: `ensures` of an outline is not checked by itself | fixed in `d507413`, read |
| P7 | wrong refutation | flow: an outline in a function with `decreases _` | fixed in `d507413`, read |
| P8 | low, nothing reaches it that I found | flow: results given to several variables skip the check of their form | fixed in `d507413`, read |
| P9 | build | solver: `feLowered{c}` in `raw_th_match.go` has too few values | open |
| P10 | low | solver: a `match` without a default in an axiom of a domain | open |
| P11 | parity, not confirmed | solver: native can prove facts about ranks that Gobra's triggers do not reach | note only |
| P12 | low, the report | packages: an imported function whose contract alone was checked is reported as proved | open |
| P13 | note, undecided only | front end: `v, ok := e` never reaches `severalStatement`, the rewriting refuses it first | open |
| P14 | build of the tests | heap: `heapCell` is declared in `raw_heap_cells.go` and in the store test at `eeafdcc` | renamed in `4cd9885` |
| P15 | wrong refutation, and **false proof** through `refute` | heap with quantifiers: facts given to `r.always` in the body are lost for the bound variable; in phase2 since `4cd9885` | refused in `6658018`, read; the proper fix `72a23d5` was read by the first review, not here |
| P16 | half withdrawn, see P17 | heap: the capacity of an empty slice literal | `82343b6`; `s != nil` was a true finding, `cap(s) == 0` was not |
| P17 | wrong refutation, and **false proof** through `refute` | heap: a variable with `@` and the array of a slice literal are not known to be not nil | fixed in `7c1dd37`, read |
| P18 | **proved where Gobra reports an error** | heap: a whole array stored from an array in memory that may be the same one | fixed in `7c1dd37`, read |
| P19 | wrong error id, partly not confirmed | heap: a whole array in memory that is compared, or stored to memory | a copy is refused in `7c1dd37`, a comparison in `2f876ba`, read |
| P20 | low, no Go execution reaches it | heap: `*p = *q` of structs whose fields are crossed | fixed in `7aafa3e`, read |
| P21 | crash, no verdict | collections, ADTs, abstraction: `collSort`, `thPlain` and `absComparableType` do not end for `type T seq[T]` | open, does not block |
| P22 | **proved where Gobra reports an error**, and wrong refutations | design of quantified permission: an index that `inv` does not find is not given up | corrected in the design at `4210771`, read; no code yet |
| P23 | **false proof** if the code follows the text | design of quantified permission: names made while the body is read stay with the index constant | corrected in the design at `4210771`, read; no code yet |
| P24 | low, not said | design of quantified permission: bodies of predicates, `assume`, what is known after a goal | corrected in the design at `4210771`, read; no code yet |
| P25 | **proved where Gobra reports an error** | heap `share`: a `return` inside a loop writes the shared result with the frame of the loop | fixed in `00f0b87`, read |
| P26 | wrong type error | heap `share`: `x[:]` of a shared name in a contract | refused since `60ff525`, read |
| P27 | lost verdicts, not reachable yet | strings: one `string(b)` can make every query of the function partial, its entry too | open, does not block |
| P28 | **false proof** | quantifiers: a bound pointer to a struct ranges over the pointers to every struct | fixed in `1163c53` for what it names, read; see P29 |
| P29 | **false proof** | quantifiers: a bound array of pointers ranges over arrays of every pointer type | open |
| P30 | wrong control | heap: `map-in-memory` compares two maps with `==`, a type error in Gobra | open, does not block |

## 1. Heap, `39ba65b`, and its own changes up to `1bde824`

Read whole: `raw_heap_cells.go`, `raw_heap_lower.go`, `raw_heap_store.go`, `raw_heap_amount.go`,
`raw_heap_entry.go`. In `1bde824` the difference of `cells`, `lower` and `store` to `39ba65b`, which is
`new(T)` and `&T{..}` as `Makes`. Not read: `raw_heap.go`, `raw_heap_scope.go` beyond a glance, the tests, and
whether the types lane admits each program below.

**From the proof side, at `c0159ff`: cleared.** At `1bde824` it was not, because of P1 and P2.

The fixes, read as the difference `1bde824..c0159ff` of `cells`, `lower` and `store`. A location of struct or array type has a sort of its own, and
`heapCell` refuses it in inhale, exhale, `held`, read, write, `new(T)`, and each field of `&T{..}`; its address may still be taken. So the right
program of P2 is undecided now, not refuted. A store sets its site first. `heapGained` and `heapTaken` give a negative amount its own reason, at the site of the
clause. `heapStoreOf` and `unsupported` get a `token.Position`. New there: `+=`, `-=`, `++` and `--` through a location read the
old value under its own demand before the write, for integers only, and a value of another sort than its cell is refused.

### P1. A cell where Gobra has none

`heapElemSort` (`raw_heap_cells.go:181`) gives sort Ref for a struct or an array of any size, and
`heapLocOf` (`:67`) makes a location of it. `INTEGRATION.md` section 3 says that a pointer to a struct
without fields is refused; only `heapNewStruct` does so.

    requires acc(p)
    func f(p *struct{}) {
        assert p != nil
    }

Native: inhales a chunk at `p`, and `Facts` gives `0 < held ==> p != nil`: proved. Gobra: the footprint of
a struct is the conjunction over its fields (`U/translator/encodings/structs/SharedStructComponent.scala:60-69`),
here `true`, so `assert_error:assertion_error`. In the same way `acc(p) && acc(q)` proves `p != q`, and
`*[0]int` does both.

### P2. A struct in memory is not its fields

The same location for a struct *with* fields is one chunk at `p` of sort Ref. Nothing relates it
to the chunks at `field_i(p)`, which every read of `p.x` asks for.

    type pair struct { x, y int }

    requires acc(p)
    ensures  acc(p) && p.x == 1
    func set(p *pair) { p.x = 1 }

Gobra verifies it. Native refutes it with `assignment_error:permission_error`. By a rough search of the text, 53
files have `acc` of a parameter that is a pointer to a struct. `new(T)` of a struct has the same fault
(`heapNewValue`): one cell with the value nil, and `p := new(pair); p.x = 1` is refuted. The other way round,

    requires acc(p)
    func g(p *pair) { refute acc(&p.x) }

is proved by native, and is `refute_error:refutation_true_error` in Gobra.

*Fix for both.* An address of type struct or array stays a reference, since `&p.inner` is needed. But inhale,
exhale, `held`, read, write and `new` must refuse a location whose cell has such a type, until they run over
the fields, and a struct without fields always. The check belongs in one function that all six call.
`heapNewStruct` makes a cell of its own for a field that is itself a struct or an array: it needs the same check.

### P3. The site of a store

`heapStoreStmt` evaluates the right side (`raw_heap_lower.go:332`) and the place (`:336`) and sets `r.site` at `:347`.
`feLowered.statement` sets none before it calls the handler. So the reads report the site of whatever ran before:

    requires acc(x)
    func f(x, y *int) { *x = *y }

Native: `contract_not_well_formed:permission_error`, left over from `requires`. Gobra:
`assignment_error:permission_error`. After a call the site can be empty, and the function is refused. *Fix:*
`r.site = "assignment_error"` as the first line, and no restoring: every statement sets its own.

### P4. Three places do not compile

`heapStoreOf` takes a `token.Pos` (`raw_heap_cells.go:258`) and gets a `token.Position` at `raw_heap_cells.go:341`
and `raw_heap_lower.go:194`. `unsupported` takes a `token.Position` and gets `token.NoPos` at `raw_heap_store.go:485`.

### P5. The reason of a negative amount

`exhale`, `heapExhaleClause` and the wildcard case pass all goals of `Exhale` to `heapCheck` with
`permission_error`. The first goal is `0 <= amount`, for which Gobra has `negative_permission_error`
(`U/reporting/DefaultErrorBackTranslator.scala:73`). *Fix:* record `goals[0]` under that reason. Both
`inhale`s name `contract_not_well_formed` themselves; in a predicate Gobra says `predicate_not_well_defined`
(`issues/001057-2.gobra`), and in an invariant `invariant_not_well_formed`. Take `r.site`.

### Checked and right

- *`r.define`.* The wildcard that is inhaled has `0 < c` only: some `c` satisfies it whatever the rest is.
  A name for a term is equal to that term: the same. No other call in this lane.
- *`r.always`.* `rev_i(field_i(p)) == p` and `field_i(nil) == nil`: true. `first` and `second` need
  `a != nil && 0 <= i < len`, and elements of nil are nil: true, and there is a model of all of them. A new
  reference is not nil: true of the constant wherever it is mentioned. The slice functions pass the length of the slice for that of
  the array. That gives fewer facts, never a false one, but with an offset it will refute
  true programs once slices arrive.
- *`ReadTerm`.* The nested `Ite` always has a value. Where two chunks are at one place and both hold something,
  `Facts` makes them equal on the path, so the order of the list proves nothing more. A chunk with amount 0 is passed over.
  The goal `0 < held` is recorded before the value is used.
- *Goals before facts.* `held <= 1` is assumed after `0 <= amount` was recorded, in every inhale and exhale. A
  wildcard that is taken has `0 < held` recorded first; in `heapExhaleSmall` the fact is guarded by `0 < amount`. An
  inhale records `0 <= amount`, so no path goes on with a negative chunk unrecorded.
- *Aliasing.* Everything asks equality of terms. Cells with different sorts are never one.
- *`p == q`* is equality of references, as in `PointerEncoding.scala:44-47`.
- *`Makes`.* The state with the new cells is handed on, and the store's facts after the goals. Values are read before
  the cells exist. Nothing says that a new cell differs from another except what is held, as in Gobra.
- *States are copied* before a store is replaced, so an `assert` gives nothing away.

## 3. Flow on the shared path, `ae43bf0`, and its changes up to `336c8a1`

Read whole: `raw_flow_range.go`, `raw_flow_outline.go`, `raw_flow_defer.go`, `raw_flow_shared.go`, `raw_flow_rewrite.go`, and
of the last commits the difference of these five (allocations are lifted like calls). Read for them: `loop`, `framed`,
`loopWrites`, `writes`, `callStatement`, `ends`, `program`, `clauses`, `cycle`, `proveCycle`.
Not read: `raw_flow_packages.go` and everything else of `2173afa`, which the lane calls in progress.

**From the proof side, at `d507413`: all of it is cleared, outline too.** At `336c8a1` outline was not, because of P6.

The fixes at `d507413`: `flowOutlineEnsures` evaluates `ensures` after `requires`, with empty stores and any value for what the body
may assign, and keeps only the points; `flowOutlineCall` then drops its own. A wildcard asks nothing of an outline. Values go to
variables and results through `convertStatement` and `converted`, which convert or stop, and `flowRewriter.place` refuses
a lifted value of another form for a place in memory.

### P6. `ensures` of an outline by itself

Gobra makes a method of the outline (`U/translator/library/outlines/OutlinesImpl.scala:43`), and Viper checks that a
postcondition has a value from `requires` alone, with a heap that holds only what `ensures` itself has named so far.
`flowOutlineFunction` evaluates it only at the end of the body, with what the body still holds (`raw_flow_outline.go:301`), and
`flowOutlineCall` with what the caller holds.

    requires acc(x)
    func f(x *int) {
        requires acc(x, 1/2)
        ensures  *x == *x
        outline (
            y := 1
        )
    }

Native: the body has its half, the caller has kept the other half, and all is proved. Gobra:
`contract_not_well_formed:permission_error` at `ensures`. For functions `feLowered.contract` does this check.

*Fix,* after `r.entry = s` in `flowOutlineFunction`: a copy of `s` with every store empty and with the variables of
`flowOutlineWrites` given to `flowUnset`; under `r.from(s, ..)`, `r.assume` each `ensures` in it, stop when it is
impossible, keep the points, and drop the state. The points that `flowOutlineCall` records while it assumes
`ensures` are then superfluous.

### P7. An outline in a function with `decreases _`

`flowOutlineCall` (`:239`) refutes an outline without a measure if the function has any measure. Silver asks only if
the function has a *tuple* (`MethodCheck.scala`, `getMethodDecreasesSpecification(..).tuple`; `None` makes no check),
and a wildcard is none.

    decreases _
    func f() { outline ( x := 1 ) }

Gobra verifies it, native reports `function_termination_error`. No file of the corpus has both. *Fix:* skip the check if
the measure is a wildcard.

### P8. Several results

`x = f()` is checked with `feSameForm`. `x, y = f()` goes through new names (`fromCall`), which have the types of the results, and
the assignment from them checks nothing. So an `int` can be put as it is into a variable of type `perm` or of an interface.
Whatever I followed from there is refused later, by its sort. It should not rest on that. *Fix:* in `fromCall`, on the shared path,
refuse a result whose form is not that of the variable.

### Checked and right

- *Outline, what is forgotten.* `flowOutlineWrites` has assignments, `++`, declarations, `:|`, the havoc of a range and nested
  outlines; a closure or an unknown statement makes it unknown, and that refuses. Temporaries of the rewriting are not read outside.
  What is forgotten is what Gobra has as results: variables that the body modifies. Memory is given away by `requires`.
- *Outline, its body* starts with an empty store, any value for every variable, and `requires`. `before` reads the start, variables
  included.
- *Outline with `decreases`.* Calls, loops without a measure, `go` and nested outlines without one are refused. Loops
  in it check their measures. Without `decreases`, a function with a tuple is refuted, as upstream.
- *Outline, recursion.* The function depends on its outlines, and the outline on what it calls. No outline has the
  `CycleRule`, so a cycle through one is undecided.
- *Range.* The rewriting has the same statements and invariants as `Desugar.scala:1150-1257` and `:1296-1398`, in the same order: also
  `i0 == i` after the user's invariants with `=`, arbitrary `i` and `v` for length 0 with `:=`, and none changed with `=`. The slice
  and its length are read once. The value needs permission under `no_permission_to_range_expression`. A range over a map is refused.
- *Defer.* Every `return`, also one inside a loop, gets the frames back, assigns the results, runs the calls whose flag is set, last statement first,
  and then meets `ensures`, as `DeferEncoding.scala` has it. Arguments and a pointer receiver are read at the statement. In a loop, and two on
  one line, are refused.
- *Shared rewriting.* `same` and `typed` give a new node only the type of a node with the same value, or that of its place where an integer
  stands for a permission. `everyNodeTyped` refuses what has none. Declarations stay the same nodes, so `ends` finds cycles. Calls
  and allocations are lifted from left to right; behind `&&` and `||`, in conditions of loops and in cases they are refused.

## 2. Solver, `861552c`

Read whole: `solver/logic/data.go`, `replace.go`; `solver/smt/data.go`, `define.go`, `demand.go`, `quantify.go`, `infer.go`,
`smt.go`, `closure.go`; `F/raw_th_adt.go`, `raw_th_match.go`, `raw_th_domain.go`, `raw_th_quantifier.go`. In part:
`term.go` (identity of terms, `Fresh`), `boolean.go` (`Not`, `Ite`, `Eq`). Compared with
`U/translator/encodings/adts/AdtEncoding.scala`. Not read:
`logic/collection.go`, `value.go`, `evalcoll.go`, `replay.go`, `smt/model.go`, `simplex.go`, `product.go`, and all tests. An error in the
replay or the model gives a wrong counterexample, and so can also let a `refute` succeed; no clearance here covers that.

**From the proof side: may be merged once P9 compiles.** I found no false proof that a file can reach.

### P9. `feLowered{c}`

`raw_th_match.go`, `thMatchWrites`, writes `feLowered{c}`. The type has two fields on this lane and three on `lane/frontend`, so this does
not compile. *Fix:* `feLowered{c: c}`, as in `raw_flow_outline.go`.

### P10. A match without a default in an axiom

`thAxioms` drops every point that the axiom records, "functions in an axiom are total". `thMatchValue` lets the last case stand for all
others, because the point says that one fits. Without the point the axiom says more than was written:

    type D domain {
        func f(l T) int
        axiom { forall l T :: f(l) == match l { case nil{}: 0 } }
    }

gives `f(l) == 0` for every `l`, `cons` too. What Gobra does with the `asserting` that it makes there I did not find out. *Fix:* refuse the
axiom if evaluating it recorded a point. (An index out of range is refused already, since no site is set.)

### P11. More than the triggers give

Gobra has the rank axioms under the trigger `rank(C(..))` only (`AdtEncoding.scala`, `defsRankPerClause`). Native refutes any value that is
a part of itself, also if no `len` is written: `assert l != cons{1, l}` is proved. It is true, but upstream may well
report `assert_error`. I found no upstream file that shows it, and Gobra was not run. Nothing to change now.

### Checked and right

- *Datatypes.* Exactly one constructor for every value, equal applications have equal parts and the reverse, a value is made of its own fields: the axioms
  of `AdtEncoding.scala`. A field of another constructor is unspecified. The default is one unknown value for each type.
- *Rank.* Not negative, and lower for a direct part that is an ADT, not for one inside a sequence or a set: as upstream. `acyclic`
  adds only instances of this, so a cycle is refuted by the ranks and not by decree.
- *No value.* `Complete` refuses a datatype without a finite value before the search, where upstream's axioms contradict each other.
- *Lemmas.* I went through each one in `define.go` and `demand.go`. All are true in every interpretation, for some value of their fresh constants. For
  sizes: `|A u B| + |A n B| = |A| + |B|`; a union of multisets adds; `|x n y| + |x - y| = |x|` for both kinds; an inclusion
  leaves nothing outside; a literal counts equal elements once in a set and each time in a multiset; the size is the sum over the elements known
  to be present, or there is one more. Each is stated under the conditions that it needs.
- *Instances.* An instance is always `not q or body`, so a wrong match or an inferred trigger can only lose proofs.
- *A constant made in the body of a quantifier.* `isNew` compares with the counters taken before the bound variables were made. `thExpand`
  replaces each new constant by what it names, also in triggers and in quantifiers inside, and refuses one without such a
  meaning: a value read from the heap, a quotient, the result of a function with an `ensures`. A name cached before the quantifier
  cannot mention a bound variable. The level in the names of variables excludes capture, and `Abstract` checks it again.
- *Obligations of the body* are recorded for arbitrary values, under what the type and the left of `==>` say. No fact about a bound variable reaches the path.
- *Match.* The first case that fits, bindings by field, `match_error` if none may fit: as `translatePatternMatch` and `translatePatternMatchExp`. In
  a statement upstream asserts this after the bodies, native before; the error is the same. Jumps out of a case are refused.
- *Domains.* Functions are uninterpreted, axioms hold everywhere and mention no constant of a path. Contradictory axioms are trusted, as upstream; the
  entry then has no model, so native stays undecided.

## 4. Packages on the shared path, `d507413`

Read whole: `raw_flow_packages.go`, `raw_fe_load.go`; `verifyPackage` and `packageVerdict` in `cmd/goproof-native/package.go`; the hunks of `2173afa` in
`raw_fe_call.go`, `raw_fe_constant.go`, `raw_fe_ghost.go`, `raw_fe_lower.go`, `raw_fe_walk.go`; `convertStatement` and `converted`. Compared with `Desugar.scala:37-75`,
`Parser.scala:474-485` and `ParseTreeTranslator.scala:887`. Not read: the hunks in `raw_fe_check.go` beyond `lookup` and `collect`, `raw_flow_imports.go`,
`raw_package.go`, and whether the errors at an import are upstream's.

**From the proof side: cleared.**

### P12. A contract is reported as a proof

`needed` lowers an imported function that nobody calls to its contract only. If that holds, `verifyPackage` lists the function with the status
`proved`, like one whose body was checked. The verdict is right, since nothing may depend on it, but a reader of the report is told too
much. *Fix:* a mark on `Function`, and a status or reason such as "contract only, the body was not read".

### Checked and right

- *A dropped body.* It is dropped only if the function is not pure and no other identifier of any package has its name, bodies included. If something depends on
  it all the same, it goes to `Outside`, and the dependent is not proved.
- *`needed`.* Whole for what a function in the program depends on, and for every pure function; the contract for the rest. The last loop refuses
  the program if anything depends on a contract alone. Every one counts in `missing`, so one that is not proved keeps the verdict undecided. An imported
  body that Gobra would not look at can so cost a proof, never give one.
- *Names.* A qualifier belongs to the file it stands in, a local hides it, and a member of the package with its name is refused. `functionName` takes the package
  of the declaration. Two functions, or two types, with one full name are refused, also from two directories with one package clause.
- *The seal.* `lookup` stops the run after the checks. `c.pkg` is read directly in four other places: collecting names, repeated constants, `uniqueLocals`, and the test
  for a hidden import. All run in the check or the preparation of their own package, before the seal.
- *Shared maps* are keyed by nodes, entities or declarations. What is kept by name or by lane stays with its package. Clauses are filed by the position in the common file set.
- *What an imported package may have:* predicates, interfaces, ADTs, domains, closures and outlines in it are refused, so no check of theirs is lost.
- *Verdict.* A package without functions is proved only if nothing was refused and nothing needed is missing.

## Unread at the end of this queue

The parts of the solver and of the packages named above. All tests. No test file was added.

## 5. Front end, `d507413..95c904b`

Read: the differences of `raw_fe_call.go`, `raw_fe_expr.go`, `raw_fe_ghost.go`, `raw_fe_lower.go`, `raw_fe_shared.go`, `raw_fe_walk.go` and `raw_fe_load.go`, with the
functions around them. Not read: `raw_fe_lex.go`, `raw_fe_parse.go`, the change in `closure` about results or operands (all three decide what
parses, not what is proved), the tests, and the handlers of the abstraction lane that `Through`, `Several`, `Convert` and `assert type` call.

- *A place of another type.* Arguments and receivers (`bound`), several results (`callStatement`), returns and one variable (`convertStatement`), several values
  (`severalStatement`) and places in memory (`assignPlace`) all ask `fits` or `feSameForm`, and then `converted`, which converts or stops. The initial
  value of a shared variable, an operator such as `+=`, and the body of a pure function refuse another form. A comparison with an interface on
  either side goes to the lane of interfaces, for `==`, `!=`, `===` and `!==`.
- *Evaluated once, in order.* `assignPlace` evaluates the value once, before the place, as before, and gives it on as `$converted`. No source has that
  name, its type is recorded, and `within` drops it afterwards. `severalStatement` calls the rule once, uses the state that it returns, and only
  then assigns, from left to right.
- *Interfaces.* `reaches` takes a call through an interface to lead to every declared method of that name, in all packages, since they share `methods`. That
  is more than can run, never less: an embedded method is found under the type that declares it. `ends` stops if one of them leads back, and otherwise asks for the
  measure of the interface's method; that the implementations keep it is for their proofs. `bound` refuses such a call while nobody registers `Through`,
  and a pure method of an interface is refused. The dependencies are the duty of `Through`; I did not read one.
- *`x.(T)`* has no meaning of its own here. Without a handler under `assert type` it stops the run, so it cannot succeed for nothing. `x.(type)` outside a switch is refused.
- *`reveal f(x).y`.* The parser puts the form around the call and leaves the selection outside, as `REVEAL primaryExpr arguments` in `GobraParser.g4:417` does. The operand
  is then evaluated like any other: `called` finds the call behind the form, and `pureCall` records `requires` and the dependency. Two calls in the chain
  are refused, unless the last one ends it, which is then the one revealed.
- *Shared names.* Only names that the walk still finds are asked for. A construct that the walk does not know is refused by `everyNodeTyped`. A type of another package is ghost if its declaration is.

### P13. `v, ok := e`

`fromCall` in `raw_flow_rewrite.go` refuses several variables with one value that is not a call, and the rewriting runs first. So `v, ok := m[k]` and
`v, ok := i.(T)` stay undecided. When the flow lane lets them through, it must still lift calls out of the operands.

**CLEARED at `95c904b`**, for the files named above.

## 6. Heap, a struct in memory is its cells, `eeafdcc`

Read at that commit: the whole of `raw_heap_cells.go`, `raw_heap_lower.go` and `raw_heap_shared.go`, so `343e653` (variables with `@`, places of several steps) is
covered too. `raw_heap_store.go` and `raw_heap_amount.go` are those of `c0159ff`. Also `memory` and `assignedVariable` of the front end, `tyStructType`, and `absCells` with its two uses. Compared
with `SharedStructComponent.scala:60-69`, `TypeEncoding.scala:371`, `Desugar.scala:4258` and `ParseTreeTranslator.scala:136`. Not read: the tests, and how the types lane types these forms.

- *Every field once.* `heapLeaves` goes through `Fields` in order and into fields that are structs. `acc`, `new`, `&T{..}`, `@` and all three functions of `absCells` get their cells
  from it, and nothing is ever held at the struct itself. The paths differ for different cells and depend on the type alone, as `absCells` asks. A demand is made
  cell by cell on what the earlier ones left, so two names for one cell need the sum.
- *Embedded, ghost and blank fields.* All are fields upstream, in the order of the source, and all are cells here with the same index. An embedded pointer is one cell. A promoted name is refused, since only
  the struct's own fields are searched. A blank field has a name of its own upstream and an index of its own here.
- *Empty structs and arrays* are refused as leaves, at any depth: P1 and P2 stay fixed. The elements of an array of structs can be named one by one, with the facts of the element. A field of a type
  without a cell sort, such as an interface, a slice or a sized integer, refuses the whole `acc`: undecided.
- *nil.* With `field_i(nil) == nil` for every field, `acc(p)` of a struct with fields gives `p != nil`, and `acc` of nil is a permission error. As upstream.
- *Framing.* A call takes only the cells that its contract names. The chunks of other fields keep amount and value. Cells that come back have new values.
- *The whole struct as a value.* `*p`, `p.inner`, `s`, their comparison and an assignment to them go through `heapCell`, which refuses. So none is read without permission to every field.
- *Literals.* Values are read once, in the state before the memory exists, by position or by name; a missing one is the zero of its cell. A value of another sort than its cell is refused. A struct value that is no literal is refused.
- *Variables with `@`.* The reference is made at the declaration and stays through loops, since `assignedVariable` does not count a store as a write of the name. Each run of a declaration makes a new one.
- *Wildcards.* Inhaled: one constant for each cell. Taken in a clause: one part for each cell, after `0 < held` of that cell. In `absCells` one amount is below what is held at every cell; some amount is.
- *`held`* asks each cell by itself. If two fields could be one cell it would ask for less than Gobra, but it is only assumed, where less is safe. It must not be used as a goal; the interface should say so.

### P14. Two `heapCell`

At `eeafdcc` the store test declares a function of the same name, so the tests of the package do not compile. `4cd9885` renames it. The other files of the lane that I read are the same there.

**CLEARED at `eeafdcc`**, and at `4cd9885`, whose heap files outside the tests are the same. Not covered: `a5a7c72`, slices and arrays in memory.

## 7. Heap, slices and arrays in memory, `4cd9885..a5a7c72`

Read: `raw_heap_slice.go` whole, the differences of `raw_heap_cells.go` and `raw_heap_lower.go` (`shared` and `store` did not change), and `thQuantifier` with `thClose`. Compared with
`SliceEncoding.scala`, `SlicesImpl.scala`, `ArrayEncoding.scala`, `SharedArrayComponentImpl.scala`, `Desugar.scala:2893-2899` and the fixtures in `features/slices`. Not read: the tests, the typing of these forms, and the merges after `a5a7c72`.

### A correction, and `heapSlice.fresh` in phase2 at `8937811`

I passed `0 < length ==> array != nil` in `heapSlice.fresh`, also when I cleared `4cd9885`. It is false: Gobra's nil array has length 1, so a slice of it can have length 1. The heap lane found
it. No proof could rest on it, because at `4cd9885` nothing but `fresh` itself makes a `heapSlice`. At `8937811` the fact is gone and nothing else in the heap files changed. What is left,
`0 <= offset` and `0 <= length`, is true of every slice, and the array is arbitrary. **Right as it is.**

### P15. Facts about a bound variable

`thQuantifier` evaluates the body for a constant and then makes a variable of it. `HeapField`, `HeapElement` and `heapSliceOf` give their facts to `r.always`, where they speak of the constant. The
quantifier keeps none of them: `typed` has only what was added to the state.

    requires p != nil
    func f(p *[3]int) {
        assert forall i, j int :: 0 <= i && i < j && j < 3 ==> &p[i] != &p[j]
    }

Gobra has the axiom of `ArraysImpl.scala:38` for all indices and proves it. In native a counterexample may take one reference for both, so it is refuted, and `refute` of the same assertion is proved. From
`a5a7c72` on, `forall s []int :: len(s) >= 0` is refuted in the same way. An *assumed* quantifier is not affected, since the lost facts are true. This does not come from the new commit: `&p[i]` in
a quantifier is in phase2, and I missed it in section 6. *Fix,* in `thQuantifier`: for each fact that `r.always` gained during the evaluation and that mentions a bound constant, give `r.always` the closed fact, quantified over the
bound variables, with the term that it is about as its trigger. Until then, refuse the quantifier if there is such a fact.

### P16. An empty slice literal

**Corrected in section 9 (P17): the claim about `cap(s)` below is wrong.** `ctx.allocation` in line 224 also says that the array is not nil, which I overlooked.

Gobra allocates an array of type `[0]T` and slices it, so the capacity is `alen` of it, and nothing says whether that array is the nil array, of length 1 (`SliceEncoding.scala:216-233`). `heapNewSlice` gives the capacity as the number 0.

    func f() {
        s := []int{}
        assert s != nil       // Gobra proves it, native refutes it
        assert cap(s) == 0    // Gobra: assert_error:assertion_error, native proves it
    }

For Gobra `s` is never nil: either its array is not the nil array, or its capacity is 1. With the number 0 the nil array gives exactly the nil slice. The second line is true in Go, but it is not Gobra's verdict. *Fix:* `heapSliceLit` passes `heapAlen` of the new
array as the capacity. With one element or more that is the length, since the array holds cells and so is not nil. `make` is right as it is: Gobra states its capacity.

### Checked and right

- *Axioms.* `heapSliceOf` states those of `SlicesImpl.scala` for its term. `heapSliceMade` states what `smake` says of its parts only for proper parts, so a path on which they are not proper is not contradicted. `heapArrayFacts` is `emb` with `arrayNil`. All hold together in a model.
- *Aliasing.* An element is `elem(array, offset + i)` for a slice, for the slices of it and for the array itself. The sum of the offsets is one linear term, so overlapping slices meet in one cell. Permission to
  one element through two names adds up, and more than 1 contradicts `held <= 1`, as in Gobra.
- *`x[i:j]` and `x[i:j:k]`.* Offset, length and capacity as in the four functions of `SliceEncoding.scala`. Left out, `j` is `len` and `k` is `cap`. For an array both are `alen`, so slicing a nil pointer gives what Gobra gives. The check is `precondition_error:assertion_error`, as `slice-boundschecks2` has it.
- *`s[i]`* asks for permission only, not for `i < len(s)`. So does Gobra: after `make([]int, 1, 3)` both read `s[2]`, where Go panics.
- *nil.* `var s []int` is the nil slice, `s[:]` of it is nil again, and a slice of `a@ [0]int` or of `new([0]int)` is not: `slice-nil-simple1` and `slice-array-pointer-endpoint-simple1` come out right.
- *`==`* is equality of the terms, as in Gobra. Two slices of equal parts are equal.
- *`make`.* A length that is not constant, is negative or is above the capacity is refused, so is a capacity over 32. The elements between length and capacity are unknown.
- *Literals.* Keys set the index; gaps are zero; (corrected: an element after one with a key has its *position* as its index in Gobra, not the next index; the heap lane found this false proof, I had passed it; fixed in `be8fcae`) an index twice or from 32 on is refused, before anything is allocated.
- *Arrays.* `acc` of one is `acc` of each element; of length 0 it says nothing, and it does not give `p != nil`. A new reference is no longer said not to be nil: with a cell that follows from what is held, and without one Gobra does not know it either (corrected: true of `new` and `&T{..}`, wrong for a variable with `@` and for a slice literal, see P17).
- *Slices in cells* have the sort Slice, start as the nil slice, and get the axioms for the value that is read.
- *Loops.* `fresh` is a new slice, of which only the axioms are known. The old one is not kept.
- *`heapSettled`.* The facts of the store are assumed once, after all goals of an operation. No caller of `heapGain` or `heapTake` leaves it out, and a goal is never recorded with facts that rest on it.

**BLOCKED at `a5a7c72` by P16.** P15 is not new here, but it should be fixed or refused in phase2.

## 8. The stopgap for P15, `thLost`, native-parity-next `6658018`

Read: `raw_th_quantifier.go`, `always`, `define`, `termInt` in `raw_jump_terms.go`, and every place that attaches a fact or closes a quantifier in the lanes' files (`raw_abs_*`, `raw_coll_*`, `raw_fe_*`, `raw_heap_*`, `raw_th_*`).

- *Nested quantifiers.* A fact about the inner variable refuses the inner one, which stops the run. A fact about the outer variable, found while the inner body is evaluated, is not new to the inner one, stays in `r.valid`, and refuses the outer one.
- *Duplicates.* `r.always` drops a fact only if the same term is there. A fact that names a constant made since the mark cannot have been there before it, and one that came after the mark is seen in its first copy.
- *The Fresh hook.* `known` is taken before `thBound`, so its facts are seen. What it adds to the state goes into `typed`, as before.
- *Triggers* are evaluated before the call, so their facts are seen too. That refuses some quantifiers without need, never the other way round.
- *Intermediate names.* A fact may name `term#n` instead of the variable. That is also a constant made since the mark, so it is caught.
- *`r.define` and `r.meaning`* do not pass through `r.valid`, and need not: `thExpand` replaces a new constant only if its definition is an equality or a choice between two, and refuses any other. So a function with `ensures`, a quotient, a wildcard and an `unfolding` (`held ==> ..`, `raw_abs_fold.go:464`) are refused. A constant that is not in the body
  has nothing to lose.
- *Other ways to close a term.* `thAxioms` has no bound constants; a quantifier in an axiom comes here. `sliceReadable` builds its own quantifier and drops the facts of the element, but they only say that elements differ, so leaving them out cannot make permission appear or disappear at the element itself.

Every quantifier over references, slices or interface values whose body takes an address is undecided until the facts are closed.

**CLEARED at `6658018`.**

## 9. Heap, `be8fcae`: slices, T54, P16, literals with keys, whole structs and arrays

Read: `raw_heap_cells.go`, `raw_heap_lower.go` and `raw_heap_slice.go` as they are at `be8fcae`; `store`, `shared`, `amount` and `entry` are those of `4cd9885`. Of the types lane only what these call: `tyInto`, `tyStruct`, `tyArray`, `at`, `tyColumns`,
`tyFlat`, `tyBuilt`, `tyLeaves`, the two literals, `tyFieldIndex`, `tySizeZero`. Upstream: `TypeEncoding.scala:101-213`, `StructEncoding.scala:78-116`, `ArrayEncoding.scala:113-123` and `:228-237`, `:420-446`, `SliceEncoding.scala:158-234`. Not read: the tests, the rest of the types lane's
lowering, such as `len` and parts of an array value. Nothing newer than `lane/types` `9aaacab` is needed, and `be8fcae` contains it.

### P17. Memory that is not nil

`heapAllocate` says nothing of nil since `a5a7c72`, for everything that it makes. For `new(T)` and `&T{..}` that is right: `in.New` inhales the footprint and the values only (`TypeEncoding.scala:371`). But a variable declared with `@` is initialized with `&loc != nil` as well (`:119-125`), and the array of a slice
literal is allocated with it (`:141-146`, called in `SliceEncoding.scala:224`).

    func f() {
        var a@ [0]int
        assert &a != nil      // Gobra proves it; native refutes it, and proves the refute of it
        s := []int{}
        assert cap(s) == 0    // the same: the array is not the nil array, so its length is 0
    }

So P16 was right about `s != nil` and wrong about `cap(s) == 0`, and the control `empty-literal` (`f17c0d0`) expects the wrong thing of its second assert: by the source it is PROVED. *Fix:* `heapDeclare` and `heapSliceLit` give `r.always` that the new reference is not nil; `heapAlen` stays as the capacity and is then
0. In a struct declared with `@` Gobra says it of every field that is no struct, so also of a field that is an array of length 0. `make`, `new` and `&T{..}` stay as they are.

### P18. `*p = *q` for arrays

Gobra stores a whole array by `exhale Footprint[p]; inhale Footprint[p] && p == q` (`TypeEncoding.scala:172-181`). If the right side is itself a place in memory, `copyArray` keeps its *reference* (`ArrayEncoding.scala:433-442`), so its elements are read after the exhale.

    requires acc(p)
    func f(p *[2]int) {
        *p = *p
        assert p[0] == old(p[0])     // Gobra: assert_error:assertion_error; native proves it
    }

The same happens for `*p = *q` when nothing excludes `p == q`, and for an array that is a field of a struct. True in Go, but not Gobra's verdict. *Fix:* if the value is an array read from the place `q`, store `Ite(p == q, unknown, value)`, with one new constant for each cell; or refuse a store of an array whose right side is a place in memory. A literal, a
call or a variable without `@` is bound before the exhale, so there the present order is right. A struct is assigned field by field and scalars are stored by an assignment, so for a struct without arrays `*p = *p` keeps every value in both.

### P19. Error ids of a whole array

`load_error` belongs to the conversion of an array in memory to a value. A comparison of two arrays in memory does not convert them: it reads each element (`copyArray` again), so a missing permission is `assert_error:permission_error` in an assert. Native reports `load_error`. For `*p = *q` without permission to `q` the failure is in
the `inhale`, which by `DefaultErrorBackTranslator.scala:130` would be `inhale_error:permission_error`. I did not confirm that and no fixture shows it.

### Checked and right

- *Fields.* `heapSplit` and `heapJoin` go through all `Fields` in order, by the paths of `heapLeaves`: ghost, blank and embedded ones once each. A missing part is refused, not filled in.
- *Permission* is demanded for every cell, for a read `0 < held` and for a write `held >= 1`, in the order of the fields. The first cell that fails ends the path, at the position of the statement or expression.
- *Order.* All values are read into `values` before the first write. So `*p = pair{p.y, p.x}` swaps, as in Gobra. (For `*p = *q` Gobra goes field by field, see P20.) Later cells are checked in the store that the earlier writes left, which changes nothing for them unless two cells are one, and then more than 1 would have been held.
- *`heapSettled`* comes after the last cell. No goal rests on facts of a later store.
- *Types without cells.* For `[0]T` nothing is demanded and `p` may be nil: also in Gobra, where the footprint has no elements. `struct{}` is refused.
- *`+=`, `-=`, `++`, `--`* are for one integer cell only. It is read under its own demand first.
- *Literals with keys.* An element whose position is not the next index of Go is refused, for slices here and for arrays in the types lane. Both rules agree on the rest.
- *T54.* Two pointers are compared only if neither type has size zero, or if one side is the literal nil, for which Gobra too compares the references (`TypeEncoding.scala:198-213`). A variable named nil is not taken for it. `tySizeZero` is `isZeroSize`, and says yes for a type that it does not know, which refuses.
  `x == x`, which Gobra proves, is undecided.
- *Elements of a slice literal* go through `tyInto`, which converts or stops.

**BLOCKED at `be8fcae` by P17 and P18.** P19 does not block. The rest of the lane from `4cd9885` on is right as read, so I need to see only the changes for these two.

## 10. Heap, `be8fcae..7c1dd37`: the fixes for P17 and P18

Read: the differences of `raw_heap_lower.go`, `raw_heap_shared.go` and `raw_heap_slice.go`, the only heap files that changed, with `shared` in `raw_fe_walk.go`, `tyAssign`, `tyMemory`, `tyConversionValue`, `formValue`, and the changes in `docs/parity-lanes/heap`.
Upstream: `TypeEncoding.scala:112-182`, `:253`, `:339`, `LeafTypeEncoding.scala:46-53`, `StructEncoding.scala:78-116`, `ArrayEncoding.scala:172-175`, `:228-237`, `:420-446`, `Desugar.scala:1048-1070`, `:1717-1729`, `:1755-1784`, `:3058`, `Addressability.scala:84-107`. Not read: the tests.

### P17, `heapNotNil`

- *Who calls it.* `heapDeclare` and `heapSliceLit` only. `new(T)`, `&T{..}` and `make` do not get to it.
- *Upstream.* Every declaration with `@`, with a value or without, writes `in.Initialization` (`Desugar.scala:1067`), so both `a@ := v` and `var a@ T` have the fact.
- *Structs.* The recursion goes into fields that are structs and says the fact of all others, as `StructEncoding.scala:78` does. The struct itself is not nil because `field_i(nil) == nil`. The facts of the references are those of `HeapField`, for the same terms. For a struct without
  fields it says nothing, and `heapLeaves` has refused it before.
- *Always true.* `ref` is a constant of its own for each run of the declaration, also in a loop body, so some value satisfies the fact whatever the rest is. A declaration is a statement and cannot be in a quantifier. `&a` in a later quantifier adds no fact, and a part of `a` there is refused by `thLost`, as before.

### The capacity of a slice literal

`alen(ref) == n || ref == nil` and `ref != nil` give `alen(ref) == n`, and `alen(nil) == 1` is about another reference. So the two never contradict each other, for `n == 0` either, and with keys `n` is the length of the allocated array too. None of it is about the path, so an impossible path adds nothing.

### P18, what can reach a store

`heapArrayMoved` asks only about the right side itself. That is enough, because Gobra keeps a *reference* only if the right side as a whole is a place in memory. Anything else is computed before the exhale:

| Right side | Gobra | Native |
|---|---|---|
| `(*q)`, `q.f`, `s[i]`, `x` with `@` | read after the exhale | refused; parentheses are taken off |
| `S{a: *q}`, `[2]A{*q, ..}` | bound first, the array through `arrayConversion` | read first: right, also `load_error` |
| `A(*q)` | the type is that of a value (`conversionResult`), bound first | read first: right |
| `x, y = *p, *q`, and a swap | temporaries first | new names first: right |
| results of a call, `*p = f(*q)` | variables | variables: right |
| `[]A{*q}`, `&S{a: *q}` | nothing is given away, the memory is new | read first: right |
| the value for an interface | `ToInterface` | a cell of an interface type is refused |
| `old(*q)`, `c ? *q : *r` | values, bound first | refused: no array has a value in these forms |
| `unfolding`, `let` | not followed | refused |

Every store goes through `heapStoreStmt` or `heapDeclare`: `tyAssign` hands places in memory over, and a result of a call cannot go to a shared variable directly. A declaration `a@ := *q` is refused as well, although Gobra knows the values there: undecided.

### P20. Crossed fields

For `*p = *q` of structs Gobra reads and writes field after field (`StructEncoding.scala:108-115`), native reads all of `q` first. They differ only if a field of `p` is the cell of *another* field of `q`:

    requires acc(p) && &q.x == &p.y && &q.y == &p.x
    func f(p, q *pair) {
        *p = *q
        assert p.y == old(q.y)     // native proves it; by Gobra's order p.y is old(q.x)
    }

No axiom of Gobra excludes this, but no Go program can be in such a state. If `p == q`, or if the permissions show that the cells are apart, both agree. I note it because section 9 said that the order is Gobra's. It does not block.

### The controls

`empty-literal`, `memory-not-nil` and `array-self-store` expect what the source says. In `memory-not-nil`, `new(struct{})` is refused, which its text accepts.

### `new(struct{}) != nil` in phase2

It is not proved there. At `4cd9885` `heapAllocate` does say that the new reference is not nil, but `heapLeaves` then refuses a struct without fields and every array, so the run stops. The fact is without effect until something without cells is admitted. `7c1dd37` has it in the two right places only.

**CLEARED at `7c1dd37`**, with what sections 7 and 9 say of the commits before it. It needs `lane/types` `9aaacab`.

## 11. Front end, `e108cc1..9b903ac`: T59, T60, X4, X3

Read: the differences of `raw_fe_check.go`, `raw_fe_ghost.go`, `raw_fe_walk.go`, `raw_fe_call.go`, all of `raw_fe_recursive.go`, and every function of the lanes' files that calls itself, or a function that leads back to it, on a type. That list was made by a script over the text, so a walk of another shape could be missing.
Upstream: `TypeTyping.scala:108-123` and `:247-283`, `MethodCheck.scala:80-140`. Not read: the tests.

### T59, recursive types

- *Every circle is found.* `closes` runs after each declaration. While the others of a circle are unread their right side is nil, which ends the search, and the last one read finds the circle. An alias is read when it is first asked for, so a circle through one is closed by the declaration on it; a circle of aliases alone is refused in `aliased`.
- *A type that looks complete.* The whole right side of one declaration becomes `feInvalid`; no struct loses a field. A circle has a struct on the way, and that one is reported or refused by `finite`, or it has none and is refused at once. Either ends in a type error or in no verdict, so nothing is proved from such a type.
- *Errors on correct types.* An error needs both: the type contains itself by value, and Gobra's rule finds it. Pointers, slices, maps, functions, channels, interfaces and mathematical types end the search. If only one of the two holds, the file is refused. `feCircles` agrees with `isCyclic`: names by their text, arrays of a name, embedded pointers; done names are not searched again, which changes no answer.
- *Z4,* `type T struct { *T }`: refused by the search with `embedded`. The checker goes on after a refusal, but its searches for promoted members (`tyChains`, `tyTwice`, `throughPointer`, `absEmbeds`) all remember where they were.
- *Other packages* are checked before, and their declarations cannot refer back. A map with an endless key is refused.

### P21. Types made of themselves through a mathematical type

`feHolds` stops at `seq`, `set`, `mset`, `option` and `dict`, rightly for the size of a value. Three walks go on through them without remembering names: `collSort` (`raw_coll_lower.go:83`), `thPlain` (`raw_th_adt.go:339`) and `absComparableType` (`raw_abs_value.go:343`).

    ghost type T seq[T]

    ghost func f(ghost x T) { assert x == x }

Making the parameter asks for the sort of `T`, and that overflows the stack, which Go cannot recover from. The program ends without a verdict, so nothing false is proved, but a survey in one process would end with it. What Gobra answers I did not find out; no upstream file has such a declaration. A struct with `seq` of itself is fine: `collSort` has no sort for a struct.
*Fix:* `closes` refuses a declaration that comes back to itself through these five kinds without a struct or an ADT on the way.

### T60, a closure call

`stmt` now accepts `f(x) as spec{}` as a statement. The refusal in `holds` is reached on every path: `separate` visits every expression of the file, `once` skips the rule only if a child was not in order, and then either an error was reported or a node without a type was found, which the same walk refuses. Behind it nothing has a meaning for `form:as` in the lowering, `writes` does not know it, and the
executor refuses the statement.

### X4, `decreases _`

- Silver asks nothing of a caller without a *tuple* (`MethodCheck.scala:84`, `:108`, `:138`), and a wildcard is none. The body is still checked against its contract, and in a cycle only as a whole, so the caller can prove nothing about results that it could not prove without a measure.
- What it promises is assumed by Gobra too. A caller with a tuple that calls it is undecided here (`its.wildcard`).
- `decreases _ if c` is refused by `clauses`, and an error for ghost and pure functions. Several measures are refused by the checker, with an error if one has no condition. `ends` asks for exactly one without a condition itself.
- `ends` is about calls that are not pure. The rule for pure functions did not change.

### X3, the order at an interface

No measure is compared in the wrong state. With an interface `ends` stops if an implementation leads back to the caller; after that `reaches` starts at a method without a body and is false, so `smaller` is not called. If the goal is false the path ends, before `Through` has added its dependencies: that is right, since the call never runs in what is proved. Viper has the same
order (`Seqn(Seq(assertion, mc))`).

**CLEARED at `9b903ac`.**

## 12. The design of quantified permission, `f68c380`

Read: `RESOURCES.md`, *Quantified permission*, and the five `quantified-*` controls. There is no code yet. Silicon's source is not on this machine. What upstream shows here: injectivity is assumed at an inhale by default (`Config.scala:67`), a failure at an exhale has its own reason (`VerificationError.scala:686`, `VerifierError.scala:542`), the axioms of arrays and slices, and the fixtures.

### P22. An index that is not found

`inv(x)` comes from `second` and `first`, which Gobra's axiom fixes only inside the bounds of the array. The text says that the test is sound for every `x`, since `k` is a witness. That is true of what is *held*: a missed index only loses permission. It is false of what is *given up*: there a missed index keeps permission that is gone.

    requires forall i int :: 0 <= i && i < 1 ==> acc(&s[i])
    func take(s []int)

    func f() {
        d@ := [6]int{}
        c@ := [1]int{}
        b := c[1:1]
        if &b[0] == &d[5] {
            take(b)
            d[5] = 1        // Gobra: assignment_error:permission_error
        }
    }

`&b[0]` is `elem(c, 1)`, outside `c`, so nothing says that it is not `elem(d, 5)`. The goal of the call holds for `i = 0`. Then the chunk at `elem(d, 5)` asks what is wanted there: `inv` gives `5 - 1 = 4`, which is not below 1, so nothing is taken, and the write is proved. No Go execution gets there, since `&b[0]` panics, but Gobra reports the error.

The other direction is the "known difference" of the text. It is a wrong refutation and not only a missing proof, so `refute` can prove something false from it:

    requires 0 < n && p == &s[0]
    requires forall i int :: 0 <= i && i < n ==> acc(&s[i])
    func g(s []int, n int, p *int) { *p = 1 }

Nothing says `n <= len(s)`, so `second(p)` is unknown and native refutes the write. Gobra has assumed that the indices have different cells, and proves it.

*Fix for both:* give each quantified assertion an inverse of its own, a new function `inv_n`, with the path fact `forall i :: c(i) && 0 < p(i) ==> inv_n(ref(i)) == i`, triggered by `ref(i)`. At an inhale that is what Gobra assumes; at an exhale it can be satisfied once the goal of injectivity was recorded. The test `c(k) && ref(k) = x` stays. The structural inverse may be
kept where the index is known to be inside a non-nil array, since both agree there. If the function is too costly, an assertion whose indices are not known to be inside has to end undecided, on both sides.

### P23. Names inside the body

A chunk is four terms over constants that stand for the indices, and `k` is put in their place. But reading a body does not give such terms alone: `termInt` calls the element `b[i]` by a new name whose meaning speaks of the constant for `i`, and so do quotients, choices and functions. If the name stays in `c`, `ref`, the amount or the value, it does not change with `k`:

    requires forall i int :: 0 <= i && i < len(s) ==> acc(&b[i], 1/2)
    requires forall i int :: 0 <= i && i < len(s) && b[i] == 1 ==> acc(&s[i])

Then `b[i] == 1` is one unknown for all cells, and holding one cell gives all. `thClose` has the same problem and solves it with `thExpand`. *Fix:* say that the four terms are closed in that way, every new constant replaced by what it names, and refused if it names nothing. The facts of `r.always` go through `thCloseFacts`, as the text has it.

### P24. What the text should still say

- *Predicates.* `absCells` reports contents by the name of a cell, which cannot name one of unknown many. A quantified part of a predicate body has to be refused until `fold` and `unfold` can keep a function.
- *`assume`* uses `held`; for a quantified part it needs a `forall`, or a refusal.
- *After a goal.* A goal for new constants makes the path know it for these constants only. In Viper the whole assertion is known after an `assert`. Add the closed form, or later proofs are missed.
- *Chunks that are copied.* Two chunks may use the same constants for their indices. Each has to be instantiated by itself.

### Checked and right

- *Injectivity.* Assumed or left out at an inhale, checked at an exhale with two sets of constants; a reference that cannot be inverted is refused. It must be recorded before anything is taken.
- *What is left behind.* The parts of an exhale are taken at each chunk's own reference, so no quantifier over references is needed. If one chunk is underestimated at `x`, the next gives too much, which only loses proofs. One cell taken or written inside a quantified chunk needs no inverse: `ref(k) = x` is exact there.
- *Reads under several chunks.* The nested `Ite` stays, and which chunk comes first does not matter where the facts hold. A fixed function as the last case is right: it is used only where nothing is held, and the goal `0 < held` is recorded before.
- *Values.* A new function for each inhale. A loop head starts from the invariants alone, so old content cannot survive in it, and what the frame has with amount 0 is related to nothing. The condition keeps the values that its variables had when permission was gained.
- *Amounts that depend on the index* are goals for arbitrary indices, `0 <= p` first. Refusing amounts at an exhale that are not known to be positive is the safe side.
- *Wildcards.* `w(ref)` with the fact behind the goal can be satisfied for every reference at once.
- *Facts.* All three are true in every execution. For `forall p *T :: acc(&p.x)` the index *is* a reference, unlike what the text says. `rev` inverts it without bounds. The index nil makes such a clause contradictory, in Gobra too as I read it, so native stays undecided where `quantperms-simple1` is accepted.
- *Mixed bodies* are split as Silver splits them. Triggers of the source only guide the search.
- *Controls.* `cells`, `given-away`, `loop` and `not-injective` expect what follows from the sources here. In `apart` the first function needs `held <= 1` to separate two slices. That Silicon uses this bound for quantified chunks is not shown here, so its PROVED is not confirmed.

### Not shown by the sources here

Whether Silicon asks for injectivity only where the amount is positive; the order of the three goals of an exhale, so which error comes first; whether a gained wildcard is one amount for all cells; when it uses the bound of 1; and what it does with triggers that never match.

**BLOCKED by P22 and P23**, for the design. Both are changes of the text, and nothing else in it has to change.

## 13. Heap, `share`, `8adcb2b..403dc9c`

Read: `raw_heap_share.go`, the differences of `raw_heap_lower.go` and `raw_jump_exec.go`, `lowerFunction`, `check`, `heapCheck`, `heapVariable`, `function`, `short`, and the controls and references. Upstream: `Desugar.scala:624-722`, `ControlEncoding.scala:25-50`. Not read: the tests, and `methodD`, which should do for a receiver what `:674-725` does for parameters.

### P25. A return inside a loop

Gobra makes `r' := 5; goto returnLabel` of the return, where it stands (`:628-645`). Inside a loop only the invariants' permissions are held there. `jumpRun.give` runs in `done`, and by then `out.returns` has given the frame of every loop back (`raw_jump_exec.go:770`).

    ensures r == 5
    func f() (r int) {
        share r
        for {
            return 5      // Gobra: assignment_error:permission_error; native proves f
        }
    }

*Fix:* call `give` where the operands are evaluated, in the `ReturnStmt` of the executor (`:540`) and in `convertStatement`, with the state of that place, and hand no operands on. `leave` stays in `done`. The deferred call then needs no change of its own: `back` gets no operands, and the calls run on the memory that the return has
written. Control to add: the program above, and the same with `invariant acc(&r)`, which is PROVED.

### P26. A slice in a contract

The contract is typed before `share` is seen, so `ensures x[:] != nil` for a shared array `x` is reported as "not addressable". Gobra's checker goes by the name and accepts it; what its translation then does I did not find out. `heapShareContract` refuses `&` and method calls, not slices, and does not look at measures. *Fix:* `check` the operand of every `SliceExpr` too, and go
through the measures.

### Checked and right

- *Silent ends.* `heapCheck` gives false only if `check` does, and `check` only after a recorded goal that is false or after `r.stop`. The other falses of `give`, `leave`, `heapStoreCells`, `heapSplit` and `heapVariable` come after an error. `heapReadResults` ends a path only at a recorded goal that is false.
  A read whose goal is open goes on without knowing it, so a second error at `ensures` can join the first: as with every read, but Gobra reports one.
- *Several results.* They are written in order. An operand after a shared result has to be a literal or a name that is no shared result, so nothing can read what was just written; one that names an unshared result assigned before is refused as before. Operands before the first shared one are read first in both.
- *The copy's permission* is not leaked and not seen: `&x` in a contract is refused, and the name there means the parameter. If the function returns `&x`, `ensures acc(p)` is proved, in Gobra too, and that takes the permission.
- *Contracts.* `requires`, `ensures`, `old` in them and measures mean the values that were passed. `old(x)` in the body reads the copy in the entry store, where nothing is held, and fails as in Gobra.
- *Loops otherwise.* The copy needs its permission in the invariants. The reference stays the same at the head, `heapShared` stays `heapShared`.
- *Outlines* have a run of their own without `give` and `leave`, cannot contain a return, and refuse any use of a shared name. Closures are refused, and `share` must be the first statement.
- *Defer.* A return with operands is refused through `heapReadResults`, on every path that reaches the end. One without operands is right.
- *Recursion.* The measure is read from the parameters at entry, and a call puts the names of the callee in a state of its own.
- *`x := 5` on a shared result* is not refused, unlike what `REQUESTS.md` says: the rewriting makes `x = 5` of it, since the name is declared already, and that writes the copy. This is Gobra's meaning.
- *Arrays* returned from anything but a literal are refused; the others are new memory or values.

**BLOCKED at `403dc9c` by P25.**

## 14. The corrected design of quantified permission, `f68c380..4210771`

Read: the changed section of `RESOURCES.md` and the three new controls. There is no code yet, so this clears the rules and not their implementation.

- *P22.* Each chunk has a new `inv_n` for each index, known on the path as `forall i :: c(i) && 0 < p(i) ==> inv_n(ref(i)) = i`. At an inhale this is the injectivity that Gobra assumes. At an exhale it follows the goal of injectivity, so some function satisfies it. The test `c(k) && ref(k) = x` stays, so a wrong `k` gives nothing.
  An instance that the solver misses leaves `inv_n` free: then something is not proved, but nothing false is. `rev_n` for an index that is itself a reference is exact without bounds.
- *P23.* All four terms are closed with `thExpand`, and refused if a constant names nothing. Facts go through `thCloseFacts`.
- *P24.* Quantified parts of predicate bodies and of `assume` are refused, the closed form of a goal joins the path after the goal, and a chunk is instantiated by itself with all its indices.
- *Controls.* `outside-given`, `outside-held` and `named-value` expect what the sources say. What is not confirmed is named in the text.

For the code, two reminders that are no findings: an inhale has to record `c ==> 0 <= p` for arbitrary indices before the facts of the store and `inv_n` are assumed, which the text says only for giving up; and the fact about `inv_n` must stay on the path wherever its chunk goes, also into the frame of a loop.

**CLEARED at `4210771`**, for the design. `3011643` (T71), which follows it, was not read.

## 15. Heap, `share` with the fixes of P25 and P26, `60ff525`

Read: `00f0b87`, `60ff525`, the three controls, `convertStatement`, the loop's targets, and `flowDeferred`. With section 13 this is one verdict for `8adcb2b..60ff525`, but without T71 (`3011643`, in `raw_heap_cells.go` and `raw_heap_slice.go`), which is with the typing review. Not read: the tests.

- *Ways past `goBack`.* `t.returns` is called in `goBack` and by the wrapper of a loop, which passes on what it gets. Targets with `returns` are made in three places: `lowerFunction` (`done`), the loop, and `flowDeferred` (`back`). The end of a body calls `done` without operands. An outline has a run without `give`, and a return in it is a type error.
  Returns that the rewriting makes are `ReturnStmt`s. If operands should still arrive in `done`, it stops.
- *Operands* are evaluated once, converted to the type of the result, and then given, in the state where the return stands. The number is compared before `give`. A `return f()` with several results has names for them first.
- *A bare return* does not call `give`. `leave` reads the memory at the end.
- *Deferred calls* run after `give`, with the frames of the loops back, and see and change the memory of the result. `leave` comes after them. This is Gobra's order: assignments and `goto`, the calls, then `resultAssignments`.
- *A goal that is false* in `give` ends the path after it was recorded: no deferred call and no `ensures` follows it, as in Viper.
- *Functions without `share`.* `give` and `leave` are nil. `goBack` is then the loop that stood in both places before, with the same position and the same message.
- *P26.* The refusal is asked for before the reported errors, so it takes the place of the type error. It covers slices of arrays, also of parts, and the measures.

**CLEARED at `60ff525`**, for `share`; T71 is not covered.

## 16. Types lane, proof side, `2f876ba`

Read: `raw_ty_lower.go` and `raw_ty_lower_value.go` as they are there, and `raw_ty_string.go` of `846a3b5`, which is the same at `2f876ba`; also `query`, `leavesOut` and `decideCondition`. Upstream: `StringEncoding.scala`, `StructEncoding.scala:122-180`, `ArrayEncoding.scala:109-171`, `:420-446`, `ExclusiveArrayComponentImpl.scala:41-55`. Not read: the tests, and the typing side.

### P27. `string(b)` makes too much partial

`tyToString` marks its constant as incomplete, which is right. But `len(string(b))` and `string(b) + t` give `r.always` a fact that names the constant, and those facts join every query with a term. All of them are then `Partial`: a counterexample anywhere in the function decides nothing, and an entry condition with a term can never be shown to be possible, so the function is undecided whatever it does.

    requires t == "x"
    func f(t string) {
        b := []byte{1, 2}
        s := string(b)
        assert len(s) == 2        // undecided; Gobra proves f
    }

Nothing false comes from it, and the heap has no cells for bytes yet, so no program gets there today. *Fix:* put `0 <= length` of such a constant into its `r.define`, and let `query` take a fact of `r.valid` that names an incomplete constant only if the query names it as well.

### Checked and right

- *Strings, facts.* All are true in every execution. The number of a literal is made of its bytes behind a leading 1, so different bytes give different numbers. Lengths are not negative, those of literals and sums are exact. That of a part holds only behind its bounds, which are the fact's own premise. Two strings with one order number are equal, as Gobra compares the
  numbers themselves. That `"a" < "b"` and `"a" + "b" == "ab"` are not known is Gobra's state too.
- *Strings, bounds.* `s[i]` and `s[l:h]` ask what `stringIndexFunc` and `strSlice` require, as a failed precondition. `demandsOnly` drops such a point in a callee's clause at a call, rightly, since `contract` has asked it with the callee. In a `refute` it stops.
- *Strings, quantifiers.* Facts about a bound string are closed by `thCloseFacts`. The constant of `string(b)` has no value that `thSolve` finds, so it is refused there.
- *Partial.* It is computed over all formulas, definitions included, and `decideCondition` is the one place that reads it. A proof may stand; a counterexample is no decision, for `refute` as well. `string(b) == string(b)` is undecided where Gobra proves it.
- *P19.* `==`, `!=`, `===` and `!==` on a type with an array in it are refused if one side as a whole is in memory. A literal that contains `*p` converts it first, in Gobra too, so its `load_error` is right.
- *Ghost pointers* in structs and arrays are references like others. A pointer to a type of size zero keeps its refusal. Where no lane has a zero or an arbitrary value for `gpointer`, the run stops.
- *Structs and arrays.* A value of either has every field once, ghost, blank and embedded. Reads and replacements check `0 <= i` and `i < n` from outer to inner elements, the new value after them. The lengths of fresh arrays are facts of the state, and too many are refused. `==` leaves out the ghost fields of a struct and is refused for elements where Gobra and Go differ.
- *`tyPacked`.* That each part can be read back is true, and makes the terms equal exactly if the parts are. Nothing else makes such terms.

**CLEARED at `2f876ba`**, proof side, with `raw_ty_string.go`.

## 17. The fix of F41, native-parity-next `e5c3756`

Read: `raw_th_fact.go`, `thQuantifier`, `thArrayPointer`, `thAxioms`, every place that gives `r.always` a fact, and `solver/smt/infer.go` again for triggers. Upstream: `SharedStructComponentImpl.scala:52-130`, `SharedArrayComponentImpl.scala`, `StructEncoding.scala:57-64`, `MapEncoding.scala:46-51`. Not read: the tests beyond the two new ones.

### P28. The same loss for structs

Gobra gives a pointer to a struct the sort `ShStruct` of its number of fields and their sorts (`SharedStructComponentImpl.scala:119-130`), so `*S` and `*T` below are two sorts. Here both are `Ref`, and `field_0` is one function for all structs. `thArrayPointer` refuses arrays only.

    type S struct { x int }
    type T struct { y, z int }

    ensures forall p *S :: { &p.x } &p.x == nil
    func g()

    func f(q *T) {
        g()
        assert &q.y == nil      // Gobra: assert_error:assertion_error; native proves it
    }

The body has the pattern `field_0(p)`, and `field_0(q)` matches it. Without the written trigger the solver chooses the same one. The clause is no contradiction in Gobra: every `S` may have its field at nil.

*Fix, now:* let `thArrayPointer` refuse a pointer to a struct as well. Of the regressions 8 files quantify over a pointer to a named type, nearly all with `acc`, which is refused already. *Later:* name the functions `field_i` and `rev_i` after the shape of the struct, as Gobra does. Then nothing matches across shapes, since `field_i` is the only function that all structs share.
The same refusal should look into `seq`, `set`, `mset`, `option` and `dict`: `forall s seq[*S]` also ranges over every `seq[*T]`. I have no program for that one; comparing such an element with a pointer is refused at present.

### Checked and right, for arrays

- *Nested quantifiers.* The inner one closes a fact and leaves the outer constant in it. The closed fact names a constant made since the outer mark, so the outer one looks at it again, and `thUntyped` walks into the body of a `forall`.
- *Names.* `expand` runs before `thUntyped`, so a length behind `term#n` is seen.
- *A struct with an array field:* `alen(field_i(p))` names `p`, refused. *An interface, ADT, sequence, option or map* that is bound: each constant is neither Int nor Bool, refused. A bound struct is refused by `thQuantifier`, since its value is no constant.
- *A bound integer.* The element of an array, slice or sequence outside its bounds keeps its type in Gobra too, and the fact allows nil, so two types for one unspecified element do not contradict each other.
- *Axioms.* A quantifier in an axiom comes here. `thAxioms` closes nothing itself. A domain function is applied only to arguments of its type, so its patterns match no others. *Match patterns* give no facts of their own.
- *Slices.* Every bound slice has a fact with `alen`, so every quantifier over slices is refused: undecided, not wrong. *Strings, `*int`, `*bool` and maps* have one sort in Gobra as well.

**BLOCKED at `e5c3756` by P28.** F41 itself is closed. The code is in native-parity-next already, so the refusal should go there.

## 18. Collections, `cfc91c2..e070688`, proof side: request 21 and Go maps

Read: `raw_coll_gomap.go` whole, the differences of `raw_coll_convert.go` and `raw_coll_lower.go`, `collStored`, `sortOf`, `ReadTerm`, `heapPointerEq`. Upstream: `MapEncoding.scala` whole, `SliceEncoding.scala:649-695`. Not read: the tests and the typing.

### `seq` of a slice

- Each evaluation is a new constant, marked incomplete, with the store it was read in. Its length and items come by `r.define`. A sequence that satisfies them exists on every path: two equal indices get the same value from `ReadTerm` where something is held, and elsewhere each has a new constant that nothing else mentions.
- `collSliceToSeq` and `collSeqPosition` have no caller at `e070688`, so nothing rests on them yet.

### Maps

- *Reads.* `m[k]`, `v, ok`, `len`, `elem`, `domain` and `dict` read the cell in the store of the state they are evaluated in. `old` reads the entry store.
- *Two names.* A map is its reference, so a write through one name is read through the other.
- *Nil.* It reads as empty and asks for no permission, except in `dict(m)`, as `:129-130` has it. A write to nil fails, since nothing is held there.
- *Permission.* Some for each reader, all for an assignment, `assignment_error:permission_error`. `range(m)` and `acc(m)` have no meaning yet and are refused; so a map from a parameter can only be read if it is nil.
- *Keys.* Each use asks whether an interface in the key is comparable, with `assert_error:key_not_comparable_reason`. Repeated keys in a literal are `assert_error:repeated_map_key_reason`. Blank fields in a key are refused.
- *Absent keys* give the zero of the element type, and `DictGet` is used only where the key is present.
- *Loops and calls* forget what the store forgets. `m[k] = v` is no write of the variable `m`, and an assigned `m` gets a new reference at the head.
- *A new map* is a new constant whose cell is held in full. That it is not nil and differs from another held map follows from that and is not said otherwise. Upstream uses Viper's `new`; Go compares maps with nil only, so more could not be seen.
- *`r.always`.* Only the axioms of slices, comparability and struct parts get there, all true in every execution. Nothing about the content of a map does.
- *Structs in maps* are a datatype with one constructor, so a struct that is read is its fields. Types whose terms are more than their values, such as sized integers, are refused.
- *`+=` and `++`* read `m[k]` once under its own demand, and write after that.
- In a quantifier `m[k]` is refused unless the cell is the only one of its sort and is held by a known amount: the unknown last case of `ReadTerm` cannot be closed.

**CLEARED at `e070688`**, proof side.

## 19. The fix of P28, native-parity-next `1163c53`

Read: `thLosesType`, `thBound`, `thQuantifier`, `tySuchThat`, `inside`, `toItf`, `content`, `tyArray.term`, `tyFreshArray`, and every use of `Var`, `Forall`, `Exists` and `Abstract` in the lanes' files. Not read: the tests beyond the changed one.

### P29. Arrays, and pointers inside something else

`thLosesType` has no case for `array`. A bound array whose element is one scalar is one constant (`tyArray.term` gives `cols[0]`), so `thQuantifier` takes it.

    type S struct { x int }
    type T struct { y, z int }

    ensures forall a [1]*S :: { &a[0].x } &a[0].x == nil
    func g()

    func f(b [1]*T) {
        g()
        assert &b[0].y == nil      // Gobra: assert_error:assertion_error; native proves it
    }

`field_0(b[0])` matches `field_0(a[0])`, both arrays have the sort `Seq(Ref)`, and the premise `len(a) == 1` holds of `b`.

To look into the element for structs is not enough. Inside an array the element read is itself a pattern, so a pointer that has one sort in Gobra too still meets those that have another:

    ensures forall a [1]*int :: { a[0] } a[0] == nil
    func h()

    func k(b [1]*S) {
        h()
        assert b[0] == nil         // the same
    }

`*int` is `Ref` in Gobra and `*S` is not. The clause is no contradiction there, since nothing says that a `Ref` other than null exists.

*Fix:* in `thLosesType`, a case `array` and one `struct` that go into the element and the fields; and inside `array`, `seq`, `set`, `mset`, `option` and `dict` refuse *every* pointer and Go map, not only those to structs and arrays. No upstream file quantifies over such a type. The test that wants `pointer(pointer(record))` accepted may stay.

A bare `forall p *int` or a bare Go map also ranges over the pointers to structs here. I found no program for it: no function is applied both to such a pointer and to one to a struct, so nothing matches, and equations in the body only give terms of the right type. It rests on that alone. Refusing them too would cost nothing in the corpus that is not refused already.

### Checked and right

- *Other binders.* `exists` and `forall` use `thBound`; `:|` goes through `thQuantifier`; `heapOpen` calls `thBound`; quantifiers in axioms come here. `sliceReadable` and `make` bind integers only. A match pattern binds no variable of a quantifier. A closure literal is not lowered.
- *Interfaces.* You are right. `interface of T` and `content as T` are functions of their own for each type. `dyn(put(x)) == T` is stated only for terms that were boxed as `T`, and `put(content(i)) == i` only behind `dyn(i) == T`. So a pointer of another type is never the content of a bound interface.
- *Domains* are sorts of their own. *Predicates* have no `Fresh` and are refused. *Slices* are refused by their facts. A *struct* is no constant and is refused. The search through ADTs ends, and an ADT's own fields are read by functions of that ADT.

**BLOCKED at `1163c53` by P29.** P28 as it was reported is closed.

## 20. Heap, P20, `7aafa3e`

Read: `heapStoreStmt`, `heapStoreCells`, `heapCopyCells`, `heapStoreCell` and the control. The store under it (`cc2ba0f`) is the first review's.

- *Order.* Both places are fixed first, the left one before the right one, as Gobra binds them. Then each cell of `q` is read just before that of `p` is written, in the order of the fields, nested structs included. The read sees the writes before it.
- *Which statements.* Only a struct that is itself a place in memory, without a conversion. One with an array in it is refused before. Literals, calls and variables without `@` are read whole first, as before. `+=` and `++` are for integers and do not get here.
- *Fields.* Both sides are walked by the same paths, and another number or path of cells refuses. Permission is asked for every cell on both sides: some for the read, all for the write.
- *`heapStoreCell`* is the old loop body, unchanged in meaning. The facts of the store come once, after the last cell.
- Not covered by it, and without a Go execution as before: `return *q` into a shared struct whose fields are crossed with those of `q` still reads all first.

**CLEARED at `7aafa3e`**, for this change; it rests on `cc2ba0f`.

## 21. Heap, `[]byte(s)`, `be4ce21`

Read: `heapToSlice`, and `heapSliceCells`, `heapClosed`, `heapGainMany` and `HeapStore.at` as far as it uses them. Compared with `StringEncoding.scala:94-160`. The rules of quantified permission are the first review's.

- *What Gobra inhales:* full permission to each element below the length, the length, and each element equal to the byte of the string. Native says the same three things. The slice is a new constant, so its length is a fact that some value satisfies, and it is a fact of the path.
- *The byte* is the function that `s[i]` is, at the chunk's own index, so `a[i] == s[i]` holds for every `i` in range and says nothing beyond.
- *Two conversions* give two constants, and that their cells differ follows from what is held.
- *Not said,* as in Gobra: the capacity, and that the result is not nil. So `[]byte("") != nil` is not known in either.
- *A conversion between slice types* gives the same value. Any other is refused.
- *As a `Makes`* it runs as a statement, lifted from left to right, and stops the run in a contract or a quantifier.
- `heapElemSort` at this commit has no cell for a `uint8`, so the conversion ends undecided until every integer type is a scalar (`2493afb`). Then nothing says that a byte is in range, which is Gobra's state without `--overflow`.

**CLEARED at `be4ce21`**, for this change; it rests on `cc2ba0f`.

## 22. Collections, `e070688..1c4c3e1`: S3 and S4

Read: the differences of `raw_coll_convert.go` and `raw_coll_lower.go`, `collContainer`, requests 16 and 17, and the controls.

- *S3.* Only the positions of the points changed, from the index to the start of the expression. Goals, order and ids are the same, so no proof changes. For an index on a later line than its statement the line stays wrong until request 16; that is said there.
- *S4, slices.* If the goal cannot hold, the point is recorded and refutes the function, and the value after it is any sequence of the right length. In a `refute` statement the point stops the run, since its site is `load_error`. `collSliceToSeq` still has no caller.
- *S4, arrays.* `collArrayToSeq` is gone and nothing called it. An array in memory is read whole by the heap. If nothing is held there, that read gives an integer, `collContainer` finds no array and stops: the function is undecided and its recorded error is lost, until the heap does request 17. No proof comes from it.

**CLEARED at `1c4c3e1`**, proof side.

## 23. Heap, `0fcaa5c` and `74dabea`

Read: both commits, `heapLocOf`, `heapLeavesOf`, `heapLeaves`, `heapReadValue`, `heapValueOfSort`, `collMapLeaf`, and the controls. Compared with `MapEncoding.scala:46-51` and `:333-352`, and `Comparability.scala:15-50`. Not read: the tests.

### P30. The control

`outer` in `map-in-memory` has `assert k == h.m` with two maps. A map is comparable with nil only (`Comparability.scala:50`), so Gobra gives the file a `type_error`, and so does `tyComparison` here. The other expectations of the file are then never tested. *Fix:* `k === h.m`, if the ghost comparison of two maps gets a meaning, or leave the line out.

### A map in memory, `0fcaa5c`

- The value of a map is a reference, so a field, an element or a variable with `@` that has one is a cell of sort Ref, zero nil. Its content is another cell, at that reference, whose sort is a dictionary. Two cells of different sorts are never one, so `acc(&h.m)` and `acc(h.m)` do not add up.
- `acc(h.m)` reads `h.m` in the read state and asks for the permission to it, as `goE(exp)` does upstream; then it is about the one content cell. That something is held there says that the map is not nil, as for any field in Viper.
- `acc` of a map given by a quantifier: a bound map is refused by `heapTyped` unless the condition names it.

### A value after a failed check, `74dabea`

- *Nothing is lost.* `heapCheck` and `r.defined` either record the goal, false or not, or set `r.err`, which ends the run. No third way was found. Before the change the caller also went on, with the number 0.
- *Nothing is gained.* If the goal is false, the function is refuted if that place can be reached, and otherwise whatever follows cannot be reached either. The value is `heap:nothing` of the reference, or the slice whose parts are guarded by the condition that failed. So no stated fact is about a value that was not there.
- *Where points are dropped,* in the body or the contract of a callee, the callee asks for the permission itself, and the caller depends on it.
- *In a `refute`* a read without permission counts as a failure of the assertion, as in Viper. One with `load_error` stops the run.

**CLEARED at `74dabea`**, for `be4ce21`, `7aafa3e`, `0fcaa5c` and `74dabea`. All four rest on `cc2ba0f`, which the first review reads.
