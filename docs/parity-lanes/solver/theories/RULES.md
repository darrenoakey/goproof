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
- **Refused:** a permission in a case, a `return`, `break` or `continue` that leaves a case.

## Domains: `F/raw_th_domain.go`

- Functions are names of the package, ghost and pure, with exactly one result. Their values are those of an
  uninterpreted function of the solver. Values of the type are of an opaque sort.
- Axioms are Boolean and pure. They hold in every function of the file (`r.always`). They are trusted, as
  upstream: contradictory axioms prove everything.
- A false assertion in a file with an axiom over all values of a domain ends undecided, not refuted: no
  model of such an axiom can be checked completely.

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
