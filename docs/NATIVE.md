# Native GoProof preview

This is a prerelease, **not a replacement for Gobra or the historical GoProof
wrapper**. It uses a small subset of the Gobra v26.09 contract language.
The separate `goproof-native` executable cannot fall back to the old verifier.
No Java, Z3, cgo, foreign solver, or shell is required at runtime. It uses the
Go toolchain (`go env` and `go list`) for package selection and real standard
library types. Use the same Go version to build and run it, on a 64-bit host.

Use the explicit prerelease version; the root module's `@latest` still
selects the historical JVM-backed v0.1.0. See [install/PATH help](INSTALL.md).

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.1
```

From an unpacked copy of the `v0.2.0-alpha.1` source, run the installed command:

```sh
goproof-native -dir examples/timeout/fixed
goproof-native -dir examples/timeout/broken
goproof-native -dir examples/native-ranking
```

The first and third checks exit 0, proving the stated contracts for every
admitted input. The broken version exits 1 with a positive `seconds` value
whose nanosecond product is out of range. This is a violation of the
**no-overflow obligation**, not a claim that every wrapped value is negative.
The ranking example proves sorting and preservation of **two scalar scores**;
the full slice-based [`Rank`](../examples/ranking/topk.go) is **unsupported**.

## What happens when you check a package

```mermaid
flowchart LR
    S["Go source + locked Gobra contracts"] --> G["Go build selection and type checking"]
    G --> V["Path-sensitive conditions and overflow checks"]
    V --> B["Pure-Go bit vectors to SAT"]
    B --> U["UNSAT for every goal: proved"]
    B --> R["SAT: independent replay before reporting a counterexample"]
    B --> N["No decision: unknown"]
    G --> X["Unsupported source: refused"]
```

## Contract and proof boundary

- A locked `goproof.spec.json` enrolls functions and pins their contracts and
  requirements text. Use `goproof-native lock -dir PKG` after reviewing a
  spec edit. Locking itself does not run the solver. Check accepts `-dir`,
  `-spec`, `-tags` and a cumulative `-solve-timeout` after source loading.
  This development branch adds `check` (the default), `gate` and `-report`.
  A gate builds and proves the selected source snapshot concurrently and
  fails if either operation fails or the snapshot changes. JSON separates
  per-obligation proof from the overall gate verdict and identifies its backend.
  The same contract can pass for one build tag and fail for another.
- Ordinary loop-free scalar functions, named scalar inputs/results, `bool`,
  basic and named integer types, local scalar assignments, `if`, and
  `return` are supported. Contracts use `// @ requires` and `// @ ensures`.
  Result expressions can use comparisons, short-circuit Boolean operators and
  `==>` with Gobra precedence and original inputs. This development branch
  also supports scalar entry-state `old` in ensures and standalone inline
  `// @ assert` at supported statement boundaries. No cgo, assembly, shared
  state or general imports; scalar `time` constants/conversions use
  the real package types. See [source restrictions](../internal/nativegobra/front).
- Executable `+`, `-`, `*`, negation and integer conversions have exact
  checked-width conditions, on signed and unsigned types. Execution and
  mathematical specification arithmetic are distinct. The released alpha
  refuses dynamic arithmetic in `requires` and proves finite-range guards
  before using narrow `ensures` terms. In this development branch, linear
  logical arithmetic outside a machine word uses the exact integer solver.
  Runtime arithmetic retains signed/unsigned wrapping and independent overflow
  conditions even in this path. Checked integer division and remainder add
  nonzero-divisor obligations, and quotient overflow is separate. Unsupported
  nonlinear expressions and exact
  logical conversions, or failure to decide an obligation, remain `unknown`.
- The frontend builds path-sensitive obligations over the exact selected
  source snapshot. The [standalone solver](../solver/README.md) reduces the
  supported finite formulas to SAT. Only UNSAT for **all** violations counts
  as a proof. Contradictory preconditions are not counted as proof. SAT models
  are replayed on the typed terms using independent exact integer arithmetic.
  The Go frontend, encoding, and Gini solver are trusted; this is not a
  machine-checked implementation proof or a general SMT port.
- Exit 1 reports a modeled counterexample or a manifest audit failure. Exit 2
  is unsupported, unknown (including budget exhaustion), or input/tool error.
  No unhandled construct contributes a green verdict. The development branch
  also checks a limited Boolean or signed integer cell heap with literal fractions
  on pointer parameters, exact alias layouts, read/write permission checks,
  and `old(*p)`. Same-file leaf calls can transfer and return permissions directly
  or through `defer`. In annotated Go, bounded `if` paths keep separate permission
  and defer state; pure Boolean `?:` postconditions check only the selected arm.
  Conditional resource assertions remain unsupported. A heap counterexample reports a labeled abstract layout and
  entry values, not concrete addresses. General heap/predicates, quantifiers,
  and general loop/heap combinations are absent. The development
  branch verifies scalar `for` loops using invariant establishment,
  preservation, and exit; a `decreases` clause adds a termination argument.
  An insufficient invariant gives a non-proof, not an invented input defect.
  Its `doctor` command runs native positive, negative, exact-arithmetic and
  vacuity controls without needing any tool on `PATH`; `version` reports the
  built-in backend and module identities. Historical caching, toolchain commands, broader
  target support, and complete output/option parity are not available.

### Modular scalar calls

In a loop-free scalar function, a direct, same-package call may be the sole
right-hand side of `=` or `:=`, or the sole return expression. The callee must
be ordinary, nonvariadic, and loop-free, with a body, named scalar parameters,
one named scalar result, and a postcondition. Requires are checked at the call site under that path's facts.
Each call receives a fresh result constrained only by its instantiated ensures;
function bodies are proved separately, dependencies first. Recursive calls,
indirect calls, discarded results, calls embedded in expressions or contracts,
and calls with heap/shared effects are unsupported. Unbounded arithmetic in a
call contract uses the exact backend where representable; a translation limit
remains a non-proof. Dynamic narrowing conversions, division and remainder
in call contracts are refused.

A failed requires with a concrete model is reported at the call expression;
a failed callee body blocks the caller instead. A witness involving abstract
call results is reported as `unknown`, with `abstract_model_kind: "call"`, not
as a concrete counterexample. The native manifest still registers and pins all
contracts, including helper contracts. The same call mechanism applies to the
raw Boolean and checked-integer fixture subsets. See the [scalar call compatibility matrix](parity-fixtures/modular-calls.md).

## Check one Gobra file

This development branch adds `goproof-native raw FILE.gobra`. It verifies one
unmodified Gobra file, without a manifest. Integers are unbounded unless
`-overflow` is given or the file asks for it. Exit status 0 means that every
function was proved, 1 that something was refuted or ill-typed, and 2 that
nothing was established. Options it does not have are refused, never ignored. Most Gobra
features are still unsupported. See [the contract](raw-cli/CONTRACT.md).

## Compare proof to tests

Run `go test ./...` in `examples/native-ranking`: tests cover the listed
pairs. The native proof checks the contracts for all pairs of 32-bit signed
inputs, including ties and extremes. It doesn't prove anything beyond the
contract. The CLI regression suite also selects an alternate incorrect Go
body by build tag while keeping the locked contract unchanged; that variant
fails proof.

## Compatibility evidence and next missing mechanisms

See the [pinned stack](native-parity.md) and [strict acceptance fixture runner](parity-fixtures/README.md). Historical
GoProof v0.1.0 runs proved the fixed timeout and slice ranking, rejected the
broken timeout and wrong clamp, and found a missing obligation. The native
preview agrees on the timeout, clamp, and missing obligation; it refuses the
slice ranking. Native tests also adapt four CC0 scalar cases from pinned
`overflow_checks/overflow_int32.gobra` and `overflow_int64.gobra` (explicit 32-
and 64-bit Go types, guarded int8, signed→unsigned conversion). This is not a
fresh run of the full Gobra suite.

The remaining backend needs unbounded integer/permission reasoning,
quantified axioms with triggers and an incremental solver interface. These
are requirements of Silicon's encoding, not SAT features. The evidence does
not require porting every unrelated Z3 theory or tactic, nor does it yet
establish which consistent subset suffices for all relevant fixtures.
