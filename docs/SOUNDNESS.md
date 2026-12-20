# What a proof means (and does not mean)

> These boundaries apply to historical JVM-backed v0.1.0 only. The all-Go
> preview has [separate proof boundaries](NATIVE.md#contract-and-proof-boundary).

`proved` means: for every input that satisfies the preconditions, the function's body satisfies its
postconditions, assuming everything listed below. Every report repeats these boundaries.

## Trusted components

- **Gobra, Viper (Silicon), Z3 and the JVM** are trusted.
- Gobra's model of Go is a formalisation of the language. It is not mechanically tied to the `gc` compiler, so
  compiler bugs and deviations are outside the proof.
- **Listed assumptions** (`"assumptions"` in `goproof.spec.json`) are contracts that are trusted, not proved. Each
  one is printed as `ASSUMED` in every report. A proof is only as good as the assumptions it uses.

## Scope of one proof

- **Only listed obligations are proved.** Other functions in the package are removed from the staged copy, so
  calling one from proved code fails rather than being trusted.
- **Proofs are modular.** Each obligation is proved against the contracts, not the bodies, of the other listed
  functions. If a callee's contract is wrong, its own obligation fails. If the callee is an assumption, that is
  the trust you declared.
- **One build target at a time.** Only the files `go build` selects for the stated GOOS/GOARCH/tags are covered.
  Run GoProof once per configuration you care about.
- **64-bit `int` only.** GoProof refuses 32-bit GOARCH values.
- **Termination is proved only where you write `decreases`.**
- **Not supported**, and refused rather than skipped:
  - generic functions and generic receivers
  - cgo
  - block-comment specs (`/*@ ... @*/`)
  - named-integer operations whose operands cannot be rewritten faithfully
- **Not modelled by this release:**
  - concurrency
  - `unsafe`
  - reflection
  - calls into other packages (other than through Gobra's own standard-library stubs)

## Named integer types

Gobra v26.09 checks arithmetic and narrowing conversions on Go's predeclared integer types when run with
`--overflow`. It does **not** check them on named integer types such as `time.Duration` or `type Count int64`.
For example, Gobra accepts `func F(s time.Duration) time.Duration { return s * 3 }` with no warning, and with the
contract `ensures d > 0` it accepts the broken timeout from the README.

GoProof closes this gap in the staged copy only:

- Each non-constant `+ - * / % <<`, unary `-`, `op=`, `++`, `--`, and each narrowing conversion that involves a
  named integer type, is rewritten to the same operation on the underlying basic type.
  For example, `d * 2` becomes `time.Duration(int64(d) * int64(2))`. Go gives both forms identical results (same
  width, same wraparound), and Gobra checks the basic-typed form.
- Constants and same-width conversions are left alone.
- Shapes that cannot be rewritten faithfully refuse the obligation:
  - a compound assignment to an operand with side effects
  - a conversion from a float
  - a shadowed type name
  - a generic named type
- After rewriting, the staged package is type-checked again and re-scanned. Any remaining unguarded operation fails
  the obligation.
- The policy is part of every cache key, so a proof made without the guard is never reused.

The guard covers Go operators and conversions in the target function and in package-level variable initialisers.
It does not cover arithmetic inside called functions such as `time.Duration.Round`. Those are modelled by Gobra's
own stubs, and calls without a model are refused by Gobra.

## Reading results honestly

- `not-proved`, `timeout`, `deferred` and `error` all mean "not established". None of them is by itself evidence of
  a bug. Common causes are a missing loop invariant, a contract that says more than the code does, or solver time.
- `proved` does not mean the function is correct in every sense. It means the stated contract holds. A weak
  contract gives a weak guarantee, which is why GoProof asks you to write requirements first and locks them.
- Proofs can replace unit cases that check the same property under the same assumptions; they don't replace
  integration tests or checks outside the formal model. A proof covers the property you stated, for every input the
  preconditions allow; tests still cover behaviour you did not specify, integration with real dependencies, and
  everything listed under "Trusted components" and "Scope of one proof" above.
