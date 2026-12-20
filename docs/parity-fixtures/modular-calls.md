# Native modular scalar call compatibility

This matrix covers the native slice only, not Gobra parity. No reference
engine was used. Failing summary-only checks do not establish a Go bug.

| Case | Native result | Executable evidence |
|---|---|---|
| Selected target, cross-file direct call chain, unrelated failing body | Target and reachable definitions prove; unrelated body is not part of the selected proof | `internal/nativegobra/dependencies_test.go` (`TestModularSelectionProvesDefinitions`) |
| Broken or missing transitive definition | Caller is `unknown`, blocked by dependency; a locked ensures is not trust | `TestModularSelectionProvesDefinitions`, `cmd/goproof-native/calls_test.go` |
| Guarded requires, `old` bound to entry actuals, branch-local assumptions, short assignment, simple assignment, and return calls | Positive proofs; an unmet requires is a call-site counterexample, while a bad sibling path is a postcondition failure | `TestModularCallScopesAndRequires` |
| Same actuals, weak ensures, repeated calls; later requires depending on an abstract result | `unknown`, independent fresh result witnesses, no inlining or concrete parameter witness | `TestModularCallAbstractModels`, `cmd/goproof-native/calls_test.go` |
| Exact arithmetic would overflow finite representation of callee summary | Exact proof when valid; non-proof on false assertion, concrete requires failure when independent of abstract results | `TestModularExactContractCannotBeAssumedWrapped` |
| Inconsistent callee requires; call on an unreachable branch | `unknown` for selected caller, not a vacuous proof | `TestInconsistentCalleeIsNotAProof` |
| Recursion, indirect/nested calls, tuple calls, package state, cross-package call, absent ensures | Unsupported | `internal/nativegobra/front/calls_test.go` |
| Supported raw Boolean call and concrete `precondition_error` vs assertion | Native replay distinguishes the diagnostics and checks both definitions | `cmd/goproof-parity/calls_test.go` (self-contained tests, not upstream evidence) |
| Raw `--overflow --int32` modular call with a mathematical requires larger than a machine word | Both caller and callee proved using target-width scalar values plus exact logical arithmetic | `TestRawModularReplayUsesSelectedIntegerWidth` |
| Loop in caller or callee | Unsupported; no claims about modular calls composed with loop induction or termination | `TestModularCallsDoNotComposeWithLoopInduction` |
| Pinned `ref-unused-result` | Matches both annotated call-precondition failures (lines 15 and 21); the infeasible pure entry is reported as a non-proof. | `reference/unused-result.gobra`, `cmd/goproof-parity/pure_call_test.go`; original manifest and source unchanged |

Reproduce using the temporary local solver `-modfile` documented in `AGENTS.md`:

```sh
GOMAXPROCS=1 GOWORK=off CGO_ENABLED=0 go test -p=1 -parallel=1 -modfile "$modfile" \
  ./cmd/goproof-native ./cmd/goproof-parity ./internal/...
```

Unchecked raw pure Boolean functions must have one side-effect-free return
expression. Calls evaluate actual arguments and check `requires` first; a
discarded result is never an excuse to skip evaluation. The native frontend
uses the checked expression, not an assumed `ensures`, as the value. A
concrete precondition failure may be reported before dependency proof only
when no abstract call summary contributed to the body. Positive callers
remain dependency-gated. In the negative reference report, infeasibility
of the exact named callee is distinct from both proof and an inconclusive
solver run; it cannot match a success expectation or an unrelated failure.
