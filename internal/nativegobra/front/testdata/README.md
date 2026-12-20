# Native scalar assertions and `old`

Run from the module root:

```sh
CGO_ENABLED=0 GOWORK=off go test -p=1 -count=1 -v ./internal/nativegobra/front \
  -run 'TestScalarAssertionsAndOldWithNativeProver|TestUnsupportedScalarAnnotationPlacementAndScope'
```

These are standalone Go packages checked through the actual native solver;
no reference runtime is used. The relevant pinned Gobra v26.09 rules are
[`assert` and `old` grammar][grammar], [comment conversion][gobrafier], and the
[desugaring of contract input parameters to original inputs][desugar].

- `assert-old-good`: proves `old((x))` despite reassigning `x`, checks assertions
  in both branches, looks up an `if` initializer and a shadowing local, and
  guards assertion arithmetic with short-circuit implication.
- `assert-bad`: fails at the branch assertion, despite a true postcondition;
  the counterexample reaches it with `x == true`.
- `old-bad`: returning the reassigned parameter violates the postcondition.
- `old-unsupported`: a compound operand is deliberately outside this slice.
  Only unlabeled `old(parameter)` (possibly parenthesized) in `ensures` is
  supported. The parameter denotes its incoming scalar contract value; no
  mutable local, result parameter, or heap state is snapshotted.
- `assert-model-boundary`: if logical arithmetic cannot be represented by the
  finite model, the verdict is `unknown`, not a failed source assertion.

Assertions must use `//@ assert …` or `// @ assert …` on their own line at a
statement boundary in a supported body. They use current scalar local/result
values and must be Boolean. Each assertion's Boolean goal follows its own
well-definedness checks and precedes any later goal that uses its truth on that
path. Proof blocks, inline/trailing assertions, and ordinary calls are still
unsupported.

[grammar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/antlr4/GobraParser.g4
[gobrafier]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Gobrafier.scala
[desugar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala
