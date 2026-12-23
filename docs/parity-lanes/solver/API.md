# Solver API

Module `github.com/darrenoakey/goproof/solver`: pure Go, no cgo, no external
solver, imports nothing from GoProof. Two packages are for consumers:

- `solver/logic`: sorts, terms, values, and replay of a model.
- `solver/smt`: `Check`, which answers a query.

Status words: **exists** (was in the tree and tested before this lane began),
**written, not compiled** (source is committed, nothing has run it), **planned**
(no source). The status table at the end is authoritative.

## The question and its three answers

```go
package smt

type Query struct {
	Assume []*logic.Term // all of sort Bool
	Prove  *logic.Term   // sort Bool
}

type Verdict string

const (
	Unknown        Verdict = ""               // the zero value
	Holds          Verdict = "HOLDS"
	Counterexample Verdict = "COUNTEREXAMPLE"
)

type Answer struct {
	Verdict Verdict
	Model   *logic.Model // non-nil exactly when Verdict == Counterexample
	Cause   Cause        // non-empty exactly when Verdict == Unknown
	Reason  string       // the same in words: which limit, term or part
	Used    Usage        // work done, for tuning limits
}

type Cause string

const (
	CauseInput       Cause = "input"       // ill-formed query or limits
	CauseUnsupported Cause = "unsupported" // Reason names the term or part
	CauseLimit       Cause = "limit"       // Reason names the field of Limits
	CauseCanceled    Cause = "canceled"    // the caller's context ended
	CauseIncomplete  Cause = "incomplete"  // no lemma left, no model confirmed
	CauseInternal    Cause = "internal"    // a self-check failed: report it
)

func Check(ctx context.Context, b *logic.Builder, q Query, lim Limits) Answer
```

- **Holds**: every interpretation satisfying all of `Assume` satisfies `Prove`.
  If `Assume` is contradictory this is true for an empty reason. `Check` does
  not warn. Before you trust a proof, ask `Check` with the same `Assume` and
  `Prove: b.False()`: only `Counterexample` shows that the assumptions can be
  met. `Holds` there means they are contradictory; `Unknown` means not known.
- **Counterexample**: `Model` satisfies every assumption and falsifies `Prove`.
  `Check` has already replayed it with `logic.Replay`; call that again yourself
  if you store the model.
- **Unknown**: anything else, including a limit, cancellation, an ill-formed
  term, or a candidate model that did not replay. It is never evidence.

```go
type Limits struct {
	Time      time.Duration // wall clock, cooperative
	Rounds    int // SAT candidates examined
	Terms     int // distinct terms, including those the procedure creates
	Clauses   int // clauses, including lemmas
	Pivots    int // simplex pivots, summed over rounds
	Bits      int // size of any numerator or denominator in the simplex
	Instances int // quantifier instances, summed over all quantifiers
	Elements  int // elements of any one collection built for a model
}

func DefaultLimits() Limits
```

Every field must be positive; otherwise the answer is Unknown. No limit is
hidden, except that the SAT backend caps each call at 5 seconds and at its own
documented input size.

`Check` adds terms to `b`, so do not use the builder concurrently. It refuses any
query, with cause `input`, once `b.Err()` is set: a badly sorted call anywhere
spoils the builder, not only the term it returned.

## Terms

```go
package logic

type Sort struct{ /* immutable */ }
func BoolSort() *Sort
func IntSort() *Sort                 // mathematical integers
func RatSort() *Sort                 // exact rationals: permission amounts
func Opaque(name string) *Sort       // uninterpreted, unbounded, non-empty
func SeqOf(elem *Sort) *Sort
func SetOf(elem *Sort) *Sort         // finite
func MultisetOf(elem *Sort) *Sort    // finite
func OptionOf(elem *Sort) *Sort
func ArrayOf(key, value *Sort) *Sort // total
func DictOf(key, value *Sort) *Sort  // finite domain
func (s *Sort) String() string
func (s *Sort) Equal(t *Sort) bool

func NewBuilder() *Builder
func (b *Builder) Err() error
```

Terms are immutable and shared: equal terms from one builder are the same
pointer. A builder is not safe for concurrent use. Do not mix terms of two
builders. A badly sorted call records the first error, returned by `Err`, and
yields a term which `Check` refuses, so calls can be nested without checking
each one.

```go
func (t *Term) Key() string
func (t *Term) Sort() *Sort
```

Equal keys mean the same term, across builders and runs of one version of this
module: a key is the SHA-256 of the canonical form, and does not depend on the
order in which terms were built. A constant from `Fresh` is the exception, since
its name is a counter. Construction puts terms in a canonical form (sums, `And`,
`Or`, comparisons, the two sides of `Eq`), so some logically equal terms get one
key; most do not, and different keys say nothing.

```go
// Every method below is on *Builder and returns *Term unless shown.
Const(name string, s *Sort)          // free constant; one sort per name;
                                     // names starting with "!" are refused
Fresh(hint string, s *Sort)          // a constant used nowhere else
Func(name string, in []*Sort, out *Sort) *Func
Apply(f *Func, args ...*Term)

True() False() Bool(v bool)
Not(a) And(a...) Or(a...) Implies(a, c) Iff(a, c)
Ite(cond, then, else_)               // any sort
Eq(x, y)                             // any sort; extensional
Distinct(xs...)                      // pairwise

Int(v int64) BigInt(v *big.Int) Rat(v *big.Rat)
Add(xs...) Sub(x, y) Neg(x)          // two Ints or two Rats, never mixed
Scale(k *big.Rat, x)                 // on Int, k must be an integer
Min(x, y)                            // an abbreviation for Ite(Le(x, y), x, y)
ToRat(x)                             // Int to Rat
Le(x, y) Lt(x, y)
```

`Eq`, `Distinct` and `Ite` accept every sort, `Opaque` included, so references
can be compared and chosen between: `Ite(Eq(m, l), amount, zero)` with `m` and
`l` of `Opaque("Ref")` is an ordinary Rat term.

Go's fixed-width wrapping is the caller's to express, or use `bv`.

### Products and division

```go
Mul(x, y)                            // two Ints or two Rats
TruncDiv(x, y) TruncMod(x, y)        // Int: / and % of Go and of Gobra
RatDiv(x, y)                         // Rat: exact
```

`TruncDiv` rounds towards zero and `TruncMod` has the sign of `x`: -7 and 2 give
-3 and -1. Gobra uses these everywhere, in code and in specifications: all of
`in.Div` and `in.Mod` become `goIntDiv` and `goIntMod`
(`IntEncoding.scala:77-86`, `202-267`), which build Go's meaning from Viper's own
division. Viper's rounding is therefore not offered. For amounts, `n/d` of two
integers is `RatDiv(ToRat(n), ToRat(d))`, and `p/n` is `RatDiv(p, ToRat(n))`.

Division by zero has an arbitrary fixed value; the caller proves the divisor
is not zero, which Gobra requires at every `/` and `%`.

`Mul` multiplies sums out, so equal polynomials are one term. With `--disableNL`
upstream must fail to prove facts about products (`examples/disableNL.gobra`):
there, apply an uninterpreted `Func` in place of `Mul`.

### Sequences

```go
SeqLit(elem *Sort, items ...*Term)
SeqRange(lo, hi)                     // lo, lo+1, ..., hi-1; empty if hi <= lo
SeqLen(s) SeqAt(s, i) SeqConcat(s, t)
SeqTake(s, n) SeqDrop(s, n)          // n is clamped to 0..len(s)
SeqUpdate(s, i, v)                   // s itself when i is out of range
SeqHas(s, x)
```

Gobra's `s[a:b]` is `SeqTake(SeqDrop(s, a), Sub(b, a))`, in that order
(`Desugar.scala:2886-2891`): with a negative `a` nothing is dropped and `b - a`
items are taken. `s[a:]` is `SeqDrop(s, a)` and `s[:b]` is `SeqTake(s, b)`.
 `SeqAt` out of range is some
fixed but unspecified value depending only on `s` and `i`.

### Sets and multisets

```go
SetLit(elem *Sort, items ...*Term) SetRange(lo, hi)
SetUnion(s, t) SetInter(s, t) SetMinus(s, t)
SetSubset(s, t) SetHas(s, x) SetCard(s)
SeqToSet(s) BagToSet(m)

BagLit(elem *Sort, items ...*Term)   // repetition counts
BagUnion(m, n)                       // counts add
BagInter(m, n)                       // minimum of counts
BagMinus(m, n)                       // difference, never below zero
BagSubset(m, n) BagCount(m, x) BagCard(m)
SeqToBag(s) SetToBag(s)
```

`x elem m` is `Lt(Int(0), BagCount(m, x))`; `x # s` on a sequence is
`BagCount(SeqToBag(s), x)`. `mset[a..b]` is `SeqToBag(SeqRange(a, b))`.

### Options, dictionaries, arrays

```go
None(elem *Sort) Some(x) IsSome(o) Get(o) // Get(None) is unspecified

DictEmpty(key, value *Sort) DictPut(d, k, v)
DictKeys(d)                          // a set; size is SetCard(DictKeys(d))
DictGet(d, k)                        // unspecified for an absent key

ArrayFill(key *Sort, v)              // every key maps to v
Select(a, k) Store(a, k, v)
```

Arrays are compared by all entries, dictionaries by keys and by the entries
under those keys. A Gobra option turns into a collection with, for a sequence,
`Ite(IsSome(o), SeqLit(e, Get(o)), SeqLit(e))`.

### Datatypes

```go
type Constructor struct { Name string; Fields []Field }
type Field struct { Name string; Sort *Sort }

Datatype(name string) *Sort              // on *Builder; one sort per name
Constructors(s *Sort, cons ...Constructor) // declares them, exactly once
Complete() error                         // every datatype declared and inhabited
Construct(s *Sort, con string, args ...*Term)
Is(t, con string)                        // which constructor made t
Field(t, con, field string)              // unspecified for another constructor
Rank(t)                                  // Int, for termination measures
```

Values are finite trees: constructors differ, are injective, cover all values, and no
value contains itself. Name all datatypes first, then declare constructors, so that
types may refer to each other. `Check` refuses a builder that is not `Complete`: a
type such as `A { x A }` has no value, and anything would follow.
`Rank` is at least 0 and lower for each part that is itself of a datatype. Nothing
else about it can be proved, as upstream (`AdtEncoding.scala`, `rank`).
`Eq` of two applications is split into their parts when it is built.

### Unspecified values are your obligation

`SeqAt` out of range, `Get(None)`, `DictGet` of an absent key and division by
zero have a value,
because terms are total. They do not raise an error. Whether the access was
allowed is a separate query the caller must issue. `SeqUpdate` out of range
behaves the same way: prove the bound first.
They never cause Unknown by themselves: the value is arbitrary but fixed, so
`Get(None) == 12` is a counterexample and `Get(None) == Get(None)` holds.
`Model.Unspecified` lists each such access met during replay.

### Permission amounts

An amount is a `RatSort` term. The solver adds no constraint: assert
`0 <= p` and `p <= 1` where they apply. A wildcard is a fresh constant `w` with
`0 < w` and `w` below what is held. `IntSort` and `RatSort` meet only in `ToRat`.

### Quantifiers

```go
Var(name string, s *Sort)            // a bound variable, identified by name
Forall(vars []*Term, triggers [][]*Term, body *Term)
Exists(vars []*Term, triggers [][]*Term, body *Term)
```

Each trigger is a group of patterns; all patterns of one group must match, and
together they must mention every variable. Groups are alternatives. A pattern is
an `Apply` or a collection operation. A quantifier to be proved gets a fresh
witness and needs no trigger.

With an empty list, `Check` infers triggers for an assumed `Forall`, and for an
`Exists` to be proved. Patterns are the smallest applications and collection
operations of the body that mention a variable: `s[i]` and `s[i+1]`, but
`parent(n)` and not `s[parent(n)]`. Up to 8 groups that cover the variables are
used. A variable in no pattern gets the closed terms at which a comparison or
equality of the body changes its truth: `p` in `forall q :: q == p ==> ...`.
Given triggers are used as they are and nothing is added to them. Gobra allows a
bare variable as a trigger; leave such a group out. If no instance can be chosen,
`Reason` names the variable.

If a model fails at a value of a quantifier assumed to be true, `Check` adds that instance and goes
on, so quantifiers over a range get models also where no trigger matches. `Model.Failing(q)`
gives such a value. A quantifier whose body does not depend on its variables in a model,
such as `p == nil ==> f(i) == nil` with `p` not nil, needs no range.

An instance which the present candidate already satisfies is not added, so
`0 <= i && i+1 < len(s) ==> s[i] < s[i+1]` does not run past the end of `s`.

A body that was built with constants becomes a quantifier with
`Abstract(t, map[constant]variable)`, which also reaches into inner quantifiers and
refuses capture. `IsPattern(t)` and `Covers(vars, patterns)` tell what `Forall` accepts
in a trigger.

Running out of `Instances` gives Unknown. A counterexample is given
in the presence of a true `Forall` only if replay can check it completely: that
is, each variable is Bool, or Int with explicit bounds in the body, written as
`Implies(And(Le(lo, i), Lt(i, hi), ...), ...)`.

## Models and replay

```go
type Model struct {
	Consts      map[string]Value
	Unspecified []string // filled by Replay
	// and the interpretation of functions, unspecified accesses and witnesses
}
func (m *Model) Eval(t *Term) (Value, error)
func Replay(assume []*Term, prove *Term, m *Model) error // nil: confirmed

type Value struct{ /* immutable */ }
func (v Value) Key() string          // equal values have equal keys
func (v Value) String() string
func (v Value) Bool() (bool, bool)
func (v Value) Int() (*big.Int, bool)
func (v Value) Rat() (*big.Rat, bool)
func (v Value) Items() ([]Value, bool) // Seq and Set: elements
```

Replay evaluates each term from its definition over concrete finite values. It
shares no code with the procedure in `smt`.

## How theories are combined

`Check` refutes `Assume` and the negation of `Prove`. A SAT search proposes
truth values. Congruence closure and an exact simplex, with integer branching,
each check them and return a conflict clause. The two exchange equalities
between numbers. Collections have no solver of their own: their definitions
are added as valid lemmas, only where the current candidate needs them. So
Holds rests on each lemma being valid and on those two procedures;
Counterexample rests on replay alone.

## Incomplete parts

Each of these can give Unknown, and none can give a wrong answer by design:

- Integers: branching may not end on unbounded problems with no integer solution.
- Products: signs, bounds, replacing equal factors and the order of products with a common
  factor are used until the values
  fit or a limit stops the search. Bounded problems normally end. Unbounded
  ones, and those that need an invariant of higher degree, may be Unknown.
- Set sizes: every operation relates its size to those of its operands, and each
  size is held against the elements known to be present. Two unknown sets are
  split into their common part and the two differences, so inclusion with equal
  sizes gives equality. Facts that need the regions of three or more unknown
  sets at once may be Unknown.
- Sequences: equations such as `xs ++ ys == ys ++ xs` between unknowns may
  create positions until a limit stops them.
- Models: every item is made explicit only for sequences of up to 64 items. In a
  longer one, items that no term names get a default value.
- Datatypes: a candidate in which a value contains itself through a sequence, set,
  option or dictionary ends the search with Unknown.
- Arrays indexed by a finite sort other than Bool have no model.
- Constant arrays: that two of them differ at some unnamed key is not derived.
- Models: elements that nothing constrains are filled by a heuristic. If the
  result does not replay, the answer is Unknown, though a model may exist.
- Quantifiers: triggers are incomplete by nature. In a pattern, a sum is matched
  only if one variable is open in it, with factor 1 or -1: `s[i+1]`, not `s[2*i]`.

## Earlier packages, unchanged

`solver.Solve`, `lia`, `euf`, `uflia`, `bv` and `idl` keep their signatures.
Their results are `SAT`, `UNSAT` and `Unknown`; `UNSAT` of the negated goal is
what `Holds` means here.

## Status

| Part | Status |
|---|---|
| `solver.Solve`, `lia`, `euf`, `uflia`, `bv`, `idl` | exists |
| `logic`: sorts, terms, `Builder`, `Key` | written, not compiled |
| `logic`: values, models, replay | written, not compiled |
| `smt`: `Check` with Boolean structure, `Ite`, equality, functions, linear Int | written, not compiled |
| sequences, sets, multisets, options | written, not compiled |
| rational permission amounts, `ToRat` | written, not compiled |
| arrays and dictionaries | written, not compiled |
| datatypes, `Rank` | written, not compiled |
| quantifiers by trigger | written, not compiled |
| products, `TruncDiv`, `TruncMod`, `RatDiv` | written, not compiled |
| trigger inference | written, not compiled |
