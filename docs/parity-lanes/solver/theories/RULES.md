# Quantifiers, ADTs and domains

Written, not compiled. `F` is `internal/nativegobra/front`.

## Quantifiers: `F/raw_th_quantifier.go`

**Typing** is the shared core's (`raw_fe_walk.go`, `case "forall", "exists"`) and follows
`GhostExprTyping.scala:54-70`: `exists` needs a Boolean, `forall` also takes an
assertion. Upstream has its checks of triggers switched off
(`validTriggers` returns no messages), which is why the five files that expect an error about
a trigger are ignored upstream. This lane registers no typing key.

**Value.** `form:forall` and `form:exists`:

1. Each variable gets a constant that nothing else mentions. `int` and `bool` are
   made here; any other type by the `Fresh` handler of its lane, whose value must be
   one constant with a method `term(r *jumpRun) *logic.Term`. Facts that `Fresh` adds,
   such as a range, become a premise (for `exists` a conjunct).
2. The body is evaluated in a copy of the state. Its obligations are recorded there,
   for arbitrary values, under what the body has established to their left. The copy is
   dropped, so no fact about a variable reaches the path.
3. Names that were made on the way (`termInt`, `?:`) are replaced by what they name.
   They depend on the variables: left as constants they would have one value for all
   of them, and that is a false proof. A new constant without a definition refuses
   the function.
4. The constants become variables, named by level and place, so that two
   quantifiers that differ only in names are one term.

5. Facts that `r.always` got meanwhile and that name a constant made since the start are closed the same
   way (`F/raw_th_fact.go`), and the open ones dropped. The trigger is the smallest term that names all
   variables, such as `&p[i]`. What the types say of the variables is a premise; the guards of the body are
   not. An outer quantifier closes the result again, into one fact over both variables. A fact that
   cannot be closed refuses the quantifier.

What the other ways to state a fact do in a body:

| Way | In a body |
|---|---|
| `r.always` | closed, or the quantifier is refused |
| `r.define(c, c == t)`, `termInt`, a choice | `c` is replaced by what it names |
| `r.define` with anything else, a call with `ensures` | refused; also `c == 1 or c == 2`, which was read as `c == 1` before |
| `s.knowing` by the `Fresh` of a variable | becomes the premise, from its type |
| `s.knowing` later in the body | an evaluation returns no state, so it reaches the obligations of the body only |

A `Fresh` handler that gives the variable a constant with a definition (`r.define`) is refused: the bound of its
type would be missing in the quantifier and in the closed facts. It has to state it with `s.knowing`.

A definition added in a body to a constant from *before* the quantifier would be lost. No lane does that.

**What closing costs.** A closed fact joins every query over terms of its function, also the entry check.
A counterexample then needs a model that makes it true everywhere. That can be checked if the fact has a range,
like those of array and slice elements. It cannot for facts about all integers or pointers: a boxed value
(`typeOf`), or a field of a pointer that is itself quantified over. A function with such a fact can be proved, but not
refuted, and stays undecided if its `requires` needs terms.

**Rule for lanes.** A constant that is made while an expression is evaluated must
come from `sliceTerms.fresh` or `Builder.Fresh`. One made with `Builder.Const` under a
name of the lane's own is taken to mean the same in every execution. It must not
stand for anything that depends on a variable.

**Triggers** are evaluated without recording obligations and passed on. A bare
variable is no pattern here. If no group is left that mentions every variable, the
solver infers them.

**Refused:** a permission in the body. 62 of the 128 files with a quantifier have a
`forall` with `acc` inside. The keys `form:forall` and `form:exists` of `Inhale` and `Exhale` are
free for the heap lane. A handler there also sees pure bodies and must hand those to
`r.bool`.

## ADTs: `F/raw_th_adt.go`

- Constructors are names of the package, and ghost. Fields and tests (`isleaf`) of one ADT must have
  distinct names; the error is at the type. A constructor with an invalid field type gives its literals
  and patterns no type, without a second error.
- A literal has all fields by position, some by name, or none. A missing field has the default
  of its type. The default of an ADT is one unknown value (`X_default()` in `AdtEncoding.scala`).
- A field that the constructor of a value does not have is unspecified and no error, as upstream.
- `len` is the rank: not negative, and lower for a direct part of ADT type.
- The solver's datatype has the name of the declaration. **Refused:** fields of a type whose sort has more
  values than the type (sized integers, structs, pointers), embedded fields, ADTs of other packages.

## Match: `F/raw_th_match.go`

- The first case that fits wins. In an expression `default` and `case _` come last wherever they
  stand (`ParseTreeTranslator.scala`, `visitMatchExprClause`); in a statement they stand in their place.
- A statement always demands that some case fits, an expression only without a default.
  The error is `match_error` at the match. No fixture annotates it: this is read from
  `VerifierError.scala` and `AdtEncoding.scala`.
- A match with permissions in its cases, as an assertion (`F/raw_th_match_acc.go`): each case is inhaled or exhaled
  under the condition that it is the first that fits, with the amount 0 otherwise. It need not be known which
  case it is. Without a default, that some case fits is demanded on both sides.
- **Refused:** a match with a permission inside another construct that depends on a condition or inside a
  predicate, a `return`, `break` or `continue` that leaves a case.

## Domains: `F/raw_th_domain.go`

- Functions are names of the package, ghost and pure, with exactly one result. Their values are those of an
  uninterpreted function of the solver. Values of the type are of an opaque sort.
- Axioms are Boolean and pure. They hold in every function of the file (`r.always`). They are trusted, as
  upstream: contradictory axioms prove everything.
- A false assertion in a file with an axiom over all values of a domain ends undecided, not refuted: no
  model of such an axiom can be checked completely.

## Products, quotients and remainders of two unknowns

What the 48 files that KEYS.md lists under `r1` need of them, read from their text:

| Need | Files | Which |
|---|---|---|
| nothing but that equal products are equal | 25 | `Width * Height` in the import packages and the seven files that only call them, `issues/000033-*`, `000416*`, `overflow_int32`, `x * x` in `multi-channel` and `go-routines1`, `old(*x) * n` in `defer-simple-01`, `02`, `05` |
| a polynomial after one more step, `(i+1)*y == i*y + y`, and the counter replaced by its bound at the exit | 9 | `while1` and `Test2` twice each, `basic-annotations`, `total-correctness`, `range1`, `termination-fail-01`, `termination-simple-01`; the last five also halve a product |
| a product with the value of a function, `n * fac(n-1)`, and a factor that is known on the path | 6 | `opaque-fac1` to `3`, `closures-recursion1-simple`, `termination-simple-02`, `termination-fail-02` |
| signs and bounds | 2 | `disableNL_success`, `disableNL` |
| monotonicity: row `i` ends before row `n` starts | 3 | `parallel_search_replace`, three versions |
| a quotient and a remainder | 1 | `blank-identifier1` |
| products of a quantified value with one unknown | 2 | `dense_sparse_matrix`, two versions |

Most of these files are refused for other reasons too. The first four rows and the last two need only what
`solver/smt/product.go` had. For monotonicity without bounds it had points of the plane only, which may go on
until a limit. `compareProducts` adds it for products with a common factor: `x <= y` and `0 <= z` give
`x*z <= y*z`, `x < y` even `x*z + z <= y*z` on integers, and the reverse for `z <= 0`.

**Lowering, `F/raw_th_arith.go`.** The keys `bin:*:int`, `bin:/:int` and `bin:%:int`. A product with a number and a
quotient by a number other than 0 stay linear, as before. Anything else becomes a name for a term
(`Mul`, `TruncDiv`, `TruncMod`). Names in the operands are replaced by what they stand for first, so equal
polynomials are one term. A counterexample still has to replay with the real product.

**Error for a divisor of zero.** `goIntDiv` and `goIntMod` require `r != 0` (`IntEncoding.scala:200-262`), and
the translation gives a failed precondition of a function application as `precondition_error`
(`DefaultErrorBackTranslator.scala:120`). No fixture shows it.

**`--disableNL`** switches nonlinear reasoning off in Z3. `examples/disableNL.gobra` has to fail with it. The front
end refuses a file or a run with that option, so nothing is proved past it. When the option is passed on (see
REQUESTS.md), a product of unknowns is an uninterpreted function of its factors, and a quotient by an unknown is
refused. That Z3 then proves no more than this is read, not observed.

## Not settled by a fixture

- No upstream file annotates an expression that fails within a quantifier. The same
  id as outside is reported (`assert_error:seq_index_exceeds_length_error`), because the
  translation keeps the body as it is (`AssertionEncoding.scala`, `quantifier`). This is
  read from the translation, not observed.
- Whether upstream's verifier demands anything of an expression in a trigger. Here
  it does not.

## Undecided by design

- A contradictory precondition. `forall-simple1.gobra` requires
  `forall x int, y int :: x < y` and is verified upstream. Here an entry that no state
  satisfies is never a proof, so the file stays undecided.
- A precondition that quantifies over a type other than `bool` and integers in a
  range, once it reaches the solver: no model of it can be checked completely.
