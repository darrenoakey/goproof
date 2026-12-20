# Raw integer heap defer: return and exact equality

The unchanged Gobra v26.09 `defer-simple-01.gobra` now matches the strict
corpus. Its annotation-free oracle is the upstream regression expectation;
we did not execute the upstream JVM backend. The native runner proves all
eight original functions: `add`, `mult`, and `test1` through `test6`, in their
original unchecked mathematical mode.

Pinned Gobra [`Desugar.scala`][desugar] emits an explicit `Return` after
assigning any results; [`DeferEncoding.scala`][defer] activates captured
calls and executes them at normal exit. The native heap lowerer validates
all supported syntax following a return and does not execute stores, calls
or defer registrations on the already-exited path. Invalid source and
unmodeled syntax remain refused even when unreachable. A separate control
proves the correct return-time value and rejects a false postcondition.

The mathematical `mult` body and its postcondition produce the *same* exact
heap expression. Reflexivity is applied only to matching constant values,
the same symbolic variables/cells, and structurally identical exact integer
operators after generating access/definedness goals. This is not a nonlinear
solver. An unequal symbolic product is still `unknown`; checked arithmetic
continues to require overflow obligations independently.

This slice left the strict inventory at 19/25 matched, six unsupported (exit 1);
see the [matrix README](README.md) for the current count.
There is no stable release or general Gobra/Viper compatibility claim.

[desugar]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/frontend/Desugar.scala#L628-L647
[defer]: https://github.com/viperproject/gobra/blob/d2c5af5450540c502855e53f4a5af1ba7630c41f/src/main/scala/viper/gobra/translator/encodings/typeless/DeferEncoding.scala
