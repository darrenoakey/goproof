# Native proof parity: reference stack and fixture plan

**Scope:** functional verification of ordinary Go code, not a claim that a native backend implements Gobra or replaces its assurance. The reference is the existing GoProof invocation and its pinned Gobra/Silicon/Z3 pipeline. A standalone Go checker can cover a smaller, explicitly defined fragment. Agreement on fixtures is evidence about that fragment, not a soundness proof.

## Exact reference

| Layer | Pinned source or release |
|---|---|
| Gobra v26.09 | [`d2c5af5450540c502855e53f4a5af1ba7630c41f`][gobra]; jar SHA-256 `3a073bf03a033d4763f5a0a12879b2ad11d2e78475e6aa5758c73c69e44dc943` |
| ViperServer | Gobra gitlink [`99be0e6df388579d77368a41f29a8bae1a2c4400`][server] |
| Silicon | ViperServer gitlink [`6b540aa45e5af214f4727b7be463ce84b328fabd`][silicon] |
| Carbon | ViperServer gitlink [`d9a8b50384ce8c91a1ab50ac572df5d43149baa9`][carbon] |
| Silver (Viper AST and semantics) | Both backend gitlinks resolve to [`f02e7010639f314447d74732146644565aa8d135`][silver] |
| External tools | GoProof downloads Temurin JRE `21.0.13.1+2` and [Z3 `4.16.0`][z3]. Gobra’s [image build][image] also installs [Boogie builder artifact `bae82d3a7b383161`][boogie], but GoProof does not install or run it. |

Gobra's [assembly build][assembly] depends on ViperServer, which [builds against both backends][server-build]. Packaging both backends is not the same as using both. GoProof's [`prove.go`](../cmd/goproof/prove.go) stages the package, including its named-integer rewrite, then launches `java -jar gobra.jar` with explicit `--z3Exe`, a Gobra package timeout and an outer GoProof deadline. It passes `--overflow` when enabled and does not select another backend or enable Z3 API mode. When comparing results, record rewrite state, `--overflow`, `--int32`, backend, tool versions and timeouts; running a bare upstream fixture and running a staged GoProof package are not identical experiments.

## Where the proof runs

- **Front end (Gobra/Scala).** Parse and type-check Go plus specifications; desugar to Gobra's internal AST; optionally insert overflow checks; translate to a Silver/Viper program; verify and translate errors back to source. The [Gobra pipeline][pipeline] and [backend dispatch][dispatch] show this split. `--printVpr` is useful to inspect the translation; Viper text is not SMT-LIB. A different parser, encoding or back-translator can change the verdict even with the same solver.
- **Default: `SILICON`.** [Gobra's defaults][config] select direct Silicon, and its [backend option builder][backend] supplies the executable path and Gobra-specific switches (including old collection axiomatization, `--exhaleMode=1` and `--moreJoins=0` by default). Silicon symbolically executes Viper and uses its decider for proof queries; permissions, heap state, snapshots, contracts and control flow are not delegated to Z3 as Go source. Its [SMT renderer][renderer] handles integers/Booleans, permission/reference/snapshot sorts, collection and heap sorts, quantifiers and triggers; its [verifier][verifier] emits both static configuration/preamble and program-specific declarations/axioms. A Boolean or bit-vector engine alone is not a replacement for these layers.
- **Silicon ↔ Z3.** Pinned Silicon [defaults][silconfig] select `Z3` via [stdio][z3stdio], launching the explicit solver with `-smt2 -in`. The [protocol implementation][stdio] queries the version, sets up an incremental session and checks goals, by default with push, assert the negated goal, `check-sat`, pop. Only `unsat` discharges that query; `sat` and `unknown` do not. Model and reason-unknown queries are conditional. There can be multiple prover sessions; Z3 options, preamble, assertion/resource limits and process lifetime matter. Silicon also has Z3 API and cvc5 modes, but neither is this GoProof reference execution.
- **Alternative: `CARBON`.** Carbon translates Viper to Boogie IVL and generates verification conditions through Boogie rather than using Silicon's symbolic execution. Its [Boogie interface][carbon-if] launches an external Boogie process with `stdin.bpl`, writes the translated program on stdin, passes the Z3 path as `/proverOpt:PROVER_PATH=…`, and parses Boogie diagnostics. Boogie manages its solver process. `VSWITHSILICON` and `VSWITHCARBON` select the corresponding engine through ViperServer rather than introducing two more proof calculi. Carbon is a useful additional oracle where installed, not a required dependency of the current GoProof path.

## Integer and contract semantics to preserve

- **Don't call fixed-width bit-vectors a port of Gobra's integer encoding.** [Gobra `IntEncoding`][integers] represents exclusive values as Viper `Int`, not SMT bit-vectors. It uses Go-specific div/mod helpers, with nonzero-divisor obligations. Nonconstant `&`, `|`, `^`, `&^`, complement and shifts use bodyless integer-valued functions with no result postcondition; shifts additionally require a nonnegative count. Constant expressions are a different case. This explains why the upstream suite marks commutativity on *variable* bitwise operands unprovable: an exact native body model can prove it, which is a documented precision difference, not a regression to conceal.
- **Separate machine execution from logical arithmetic.** Check `int` and `uint` at the configured target width, not at an incidental host width. Gobra's [`--overflow` transform][overflow] checks bounded executable subexpressions (including intermediates) and adds checks for pure function bodies, but explicitly excludes purely logical assertions, predicates and specifications. A machine-body model must not prove a no-overflow obligation using a wrapped value; check the exact or widened result before narrowing. Specification arithmetic on the supported integer fragment must not be lowered wholesale to modular arithmetic. Test signed division/remainder, zero denominators, min/max, signed and unsigned comparisons, conversions and shift counts larger than the operand width. Reject forms whose semantics are not implemented.
- **Bind original inputs in the contract.** [Desugaring][desugar] maps pre- and postconditions to immutable input formals and named outputs; mutable body parameters get separate initialized locals. A postcondition mentioning a reassigned scalar parameter still reads its entry value. This is not a blanket snapshot of heap reachable through a reference. [Gobra's grammar][grammar] ranks `&&` above `||` above right-associative `==>` above the conditional operator; preserve grouping and guard well-definedness checks. Do not evaluate an unreachable branch or a false antecedent as if it were executed.

## Native options and the acceptance boundary

| Route | What it removes | What it does not establish |
|---|---|---|
| Go front end + external SMT-LIB/Z3 | Scala/JVM for the implemented Go fragment; solver stays out of process. A useful differential reference for the native encoding. | Not single-binary or solver-independent; still needs a sound front end, obligations and solver response handling. |
| Go front end + [Z3 Go API][z3-go] | Java and the standalone Z3 process. | Uses CGO and native Z3; not pure Go. It supplies SMT, not Gobra's source semantics or Viper verification. |
| Pure Go finite bit-vector lowering + SAT | JVM, native libraries and external solver for covered finite goals. | Does not implement unbounded Int, quantifiers, heap permissions, invariant reasoning or arbitrary modular calls. A SAT answer is useful only for the encoded formula. [GoRAC][gorac], also written in Go, generates *runtime* checks; it is not a static-proof replacement. |

Start with loop-free, scalar, typed functions and a declared contract subset. Prove under the precondition by refuting each encoded violation. Test a real counterexample by replaying reported inputs against the supported Go semantics; distinguish a proof failure from `unsupported`, timeout, `unknown`, solver error or missing obligations. No diagnostic class other than a soundly discharged obligation should count as proved. Keep a separate non-vacuity check for contradictory assumptions if required by policy; a vacuous logical implication is not evidence of realizable inputs. Do not add a finite cutoff silently to model logical integers or an unbounded loop. The native preview refuses features outside its fragment. The pinned stack is a historical comparison oracle only, never a fallback for native production or proof.

### Solver protocol milestone: exact QF_IDL

The `solver/idl` core is an independent Go implementation (not copied Z3
code). `solver/idl/smtlib` exercises the relevant stdio **envelope** in-process:
acknowledged configuration, global/scoped declarations, push, assertion,
check-sat, pop, model, and reason-unknown. It accepts only QF_IDL and does
not masquerade as Z3 or act as a fallback. Negative-cycle explanations refine
Boolean models and are validated before they can exclude an assignment.

Pinned Silicon's `z3config.smt2` explicitly disables automatic strategy
configuration and model-based quantifier instantiation, selects arithmetic
solver 2 and sets eager/pattern instantiation thresholds, SAT case splitting,
unit delay and model formatting. It also relies on `:global-decls true` in
push/pop mode and sets runtime timeout/resource options. These are observed
protocol settings, not evidence that every general Z3 theory or tactic is
used. The current adapter supports print-success, global declarations, model
production and timeout; it refuses Z3-specific configuration, quantified
axioms, general LIA/NIA, reals/permissions and UF rather than stripping them.
The `solver/lia` Go API separately handles general linear integer atoms and Boolean
combinations using exact rational elimination and sound integer branch splits.
It has no finite cutoff, but may return unknown due to its resource bounds; it
is not yet wired into the Gobra checker or the text adapter. The next solver
port targets the remaining observed mechanisms, after capturing
safe reference queries that attest their role and exact expected verdicts.

## Functional fixture matrix

The upstream rows below come from the pinned [Gobra regression tree][fixtures]. Treat `// ##(...)` as the test harness's options (pass them explicitly when invoking the CLI), and `//:: ExpectedOutput(...)` as a diagnostic at the annotated site, not an expected pass. The [regression harness][harness] also enables consistency checks, disables the pure-function termination-measure requirement (`--disablePureFunctsTerminationRequirement` in the CLI) and sets a 20-second assertion budget. These are fixture settings, not a recommendation to relax product checks. Run single fixtures in isolated packages; do not use a combined exit code to judge multiple obligations.

| Fixture / control | Reference expectation | Native assertion |
|---|---|---|
| `backends/silicon.gobra`; optional `backends/carbon.gobra` and `backends/vs-with-*.gobra` | Intentional `assert_error:assertion_error`; the configured backend must actually run. | A reachable false assertion must fail; include a reachable true companion, and separate engine/config failures from disprovals. |
| `integers/bitwise-operators-const-simple1.gobra`, `bitwise-operators-const-fail1.gobra`, `integer_bitwise_rejected.gobra`, `bitwise-or-assign.gobra` | Constant values match Go; invalid constant or unbounded-integer bitwise uses get `type_error`; `\|=` is accepted. | Check value, parser and type rejection separately; do not label mere acceptance of the assignment a semantic proof. |
| `integers/bitwise-operators-fail1.gobra` | Nonconstant commutativity assertion unproved; negative left/right shift counts produce `shift_precondition_error`. | Exact fixed-width commutativity can pass; negative shifts must still fail. Track this known divergence separately. |
| `overflow_checks/overflow_int32.gobra`, `overflow_int64.gobra`, `subexpression_overflow.gobra` | `--overflow --int32` vs `--overflow` (64-bit default) distinguish a width-sensitive increment; diagnosed sites include intermediates even when the final value could fit. | Pair 32/64-bit runs, safe/failing single-obligation controls, and proof cases for checked versus wrapped operations. Split unsupported constructs out, not out of the coverage count. |
| GoProof [`examples/timeout`](../examples/timeout), [`samples/wrong`](../examples/samples/wrong) | Timeout conversion: broken case has an overflow report, fixed case proves with the same contract; wrong clamp violates its postcondition. | Compare obligation and source site, not just package exit status. Add a scalar argument-reassignment pair (postcondition uses entry value) and a guarded implication precedence pair. |
| GoProof [`examples/ranking`](../examples/ranking), [`samples/missing`](../examples/samples/missing), [`samples/trusted`](../examples/samples/trusted), [`samples/unsupported`](../examples/samples/unsupported) | Ranking proves with loops, permissions and quantified facts; missing marker fails before proof; trusted dependencies are reported; unsupported generic function is refused. | First-fragment negative controls: outside-fragment input is not proved; missing work and assumptions remain visible. Do not claim ranking parity from bounded examples. |

Reference smoke: the SHA-256-matching jar and Z3 4.16.0 on macOS arm64 produced one intentional assertion failure for `silicon.gobra`, no errors for `bitwise-operators-const-simple1.gobra`, one assertion failure plus two negative-shift diagnostics for `bitwise-operators-fail1.gobra`, and ten versus three overflow diagnostics for the respective 32- and 64-bit files. The width-sensitive increment was diagnosed only at 32 bits. These isolated CLI runs used a 25-second package timeout, the fixture-specific flags and the harness's pure-function termination setting; they were not a run of the full Scala harness or of a native checker. Carbon was source-traced, not run.

For each row, record the toolchain, flags and fixture revision, result class (`proved`, `failed`, `unsupported`, `inconclusive`, or `tool error`), obligation/source site and any deliberate divergence. Match Gobra's stable error IDs where available rather than timestamps, solver transcript ordering or wording. For small supported widths, exhaustively cross-check native integer operations against Go; also exercise target-width boundaries. Neither those tests nor differential agreement establishes full language support.

## Acceptance gates for the remaining port

| Lane | Concrete next gate | Must remain non-proof until the gate passes |
|---|---|---|
| Gobra frontend | Pinned syntax and build/package resolution corpus, including ghost types, `old`, verified calls and termination; compare source diagnostics on positive and negative fixtures. | Rejected types/annotations, modules with unresolved imports, unknown call effects. |
| Go decision backend | Add incremental scopes and exact unbounded integer arithmetic, then uninterpreted functions and quantifier/trigger mechanisms against captured **ordinary functional** query families. Record each narrowing or unsupported command and the reference verdict. | No finite cutoff for mathematical integers, no ignored SMT options/axioms whose removal could change a verdict, no unknown as UNSAT. |
| Viper proof engine | Model heap snapshots, fractional permissions, predicates and frames, then invariant establishment/preservation, well-definedness and termination. Require the original slice-ranking example plus independent negative mutations. | No unconstrained placeholders for memory or permissions; no loop unrolling passed off as universal proof. |
| Wrapper and releases | Differential coverage of `check`, `gate`, manifests, cache invalidation, reporting/diagnostics, timeout and failure semantics, CLI/package support; clean pure-Go installs on supported platforms. | No production consumption or stable replacement until gates agree or scoped differences are explicitly resolved. |

Several of these stages can proceed independently. Prototype solver paths must
not share a proof cache with the historical stack. Keep fixtures whose expected
result is unsupported visible in the denominator until they run and agree.

## Reuse and distribution

GoProof's existing policy is [Apache-2.0 code and upstream tool downloads](../THIRD_PARTY_NOTICES.md), not redistribution. Inspect and retain applicable LICENSE/NOTICE files before copying code, resources or shipping binaries. Gobra and ViperServer are MPL-2.0 with directory exceptions (Gobra regression resources are CC0; Gobra's listed Go stubs/builtins have Go Authors notices). Silicon, Carbon and Silver have MPL-2.0 source licenses with separate notices on some resources; don't apply one repository-wide assumption to vendored files. Z3 is MIT; GoProof's Temurin runtime is GPL-2.0 with the Classpath Exception. If adding Carbon packaging, audit the exact Boogie artifact and bundled dependencies separately. An independently written encoding and the pinned functional fixtures are a smaller reuse surface than copying Gobra/Silicon implementation files or preambles.

[gobra]: https://github.com/viperproject/gobra/tree/d2c5af5450540c502855e53f4a5af1ba7630c41f
[server]: https://github.com/viperproject/viperserver/tree/99be0e6df388579d77368a41f29a8bae1a2c4400
[silicon]: https://github.com/viperproject/silicon/tree/6b540aa45e5af214f4727b7be463ce84b328fabd
[carbon]: https://github.com/viperproject/carbon/tree/d9a8b50384ce8c91a1ab50ac572df5d43149baa9
[silver]: https://github.com/viperproject/silver/tree/f02e7010639f314447d74732146644565aa8d135
[z3]: https://github.com/Z3Prover/z3/releases/tag/z3-4.16.0
[z3-go]: https://github.com/Z3Prover/z3/blob/z3-4.16.0/README.md#go
[image]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/workflow-container/Dockerfile
[boogie]: https://github.com/viperproject/boogie-builder/releases/tag/bae82d3a7b383161
[assembly]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/build.sbt
[server-build]: https://github.com/viperproject/viperserver/blob/99be0e6df388579d77368a41f29a8bae1a2c4400/build.sbt
[pipeline]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/Gobra.scala
[dispatch]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/backend/BackendVerifier.scala
[config]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Config.scala
[backend]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/backend/ViperBackends.scala
[renderer]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/decider/TermToSMTLib2Converter.scala
[verifier]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/verifier/DefaultMainVerifier.scala
[silconfig]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/Config.scala
[z3stdio]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/decider/Z3ProverStdIO.scala
[stdio]: https://github.com/viperproject/silicon/blob/6b540aa45e5af214f4727b7be463ce84b328fabd/src/main/scala/decider/ProverStdIO.scala
[carbon-if]: https://github.com/viperproject/carbon/blob/d9a8b50384ce8c91a1ab50ac572df5d43149baa9/src/main/scala/viper/carbon/verifier/BoogieInterface.scala
[integers]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/IntEncoding.scala
[overflow]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/ast/internal/transform/OverflowChecksTransform.scala
[desugar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala#L649-L706
[grammar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/antlr4/GobraParser.g4#L342-L345
[gorac]: https://github.com/viperproject/gorac/blob/6255d53a4df5cd117edb24aee7c3735a366a8860/README.md
[fixtures]: https://github.com/viperproject/gobra/tree/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/test/resources/regressions/features
[harness]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/test/scala/viper/gobra/GobraTests.scala#L51-L68
