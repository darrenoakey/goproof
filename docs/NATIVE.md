# Native GoProof prerelease

This is a prerelease, **not a replacement for Gobra or the historical GoProof
wrapper**. It uses a small subset of the Gobra v26.09 contract language.
The separate `goproof-native` executable cannot fall back to the old verifier.
No Java, Z3, cgo, foreign solver, or shell is required at runtime. It uses the
Go toolchain (`go env` and `go list`) for package selection and real standard
library types. Use the same Go version to build and run it, on a 64-bit host.

Install the pinned prerelease. See [install/PATH help](INSTALL.md) and the
[module policy](UPDATING.md) for what `@latest` selects.

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.2
```

Then run the installed command on the examples from the matching tag:

```sh
git clone --depth 1 --branch v0.2.0-alpha.2 https://github.com/darrenoakey/goproof
cd goproof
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
  The same contract can pass for one build tag and fail for another.
- Ordinary loop-free scalar functions, named scalar inputs/results, `bool`,
  basic and named integer types, local scalar assignments, `if`, and
  `return` are supported. Contracts use `// @ requires` and `// @ ensures`.
  Result expressions can use comparisons, short-circuit Boolean operators and
  `==>` with Gobra precedence and original inputs. No cgo, assembly, shared
  state, general imports, or calls; scalar `time` constants/conversions use
  the real package types. See [source restrictions](../internal/nativegobra/front).
- Executable `+`, `-`, `*`, negation and integer conversions have exact
  checked-width conditions, on signed and unsigned types. Execution and
  mathematical specification arithmetic are distinct. Dynamic arithmetic in
  `requires` is unsupported. In `ensures`, the verifier first proves that
  each evaluated logical subexpression is in range before using its finite
  representation; a failure of that check is `unknown`, not evidence that
  the original unbounded logical claim is false.
- The frontend builds path-sensitive obligations over the exact selected
  source snapshot. The [standalone solver](../solver/README.md) reduces the
  supported finite formulas to SAT. Only UNSAT for **all** violations counts
  as a proof. Contradictory preconditions are not counted as proof. SAT models
  are replayed on the typed terms using independent exact integer arithmetic.
  The Go frontend, encoding, and Gini solver are trusted; this is not a
  machine-checked implementation proof or a general SMT port.
- Exit 1 reports a modeled counterexample or a manifest audit failure. Exit 2
  is unsupported, unknown (including budget exhaustion), or input/tool error.
  No unhandled construct contributes a green verdict. Heap/permissions,
  predicates, historical heap state, quantifiers, loop invariants and
  modular calls are absent. The old wrapper's reporting, caching, build gate,
  and toolchain commands are not yet available in this prerelease.

## Compare proof to tests

Run `go test ./...` in `examples/native-ranking`: tests cover the listed
pairs. The native proof checks the contracts for all pairs of 32-bit signed
inputs, including ties and extremes. It doesn't prove anything beyond the
contract. The CLI regression suite also selects an alternate incorrect Go
body by build tag while keeping the locked contract unchanged; that variant
fails proof.

## Compatibility evidence and next missing mechanisms

See the [pinned stack and fixture matrix](native-parity.md). Historical
GoProof v0.1.0 runs proved the fixed timeout and slice ranking, rejected the
broken timeout and wrong clamp, and found a missing obligation. The native
prerelease agrees on the timeout, clamp, and missing obligation; it refuses the
slice ranking. Native tests also adapt four CC0 scalar cases from pinned
`overflow_checks/overflow_int32.gobra` and `overflow_int64.gobra` (explicit 32-
and 64-bit Go types, guarded int8, signed→unsigned conversion). This is not a
fresh run of the full Gobra suite.

The remaining backend needs unbounded integer/permission reasoning,
quantified axioms with triggers and an incremental solver interface. These
are requirements of Silicon's encoding, not SAT features. The evidence does
not require porting every unrelated Z3 theory or tactic, nor does it yet
establish which consistent subset suffices for all relevant fixtures.
