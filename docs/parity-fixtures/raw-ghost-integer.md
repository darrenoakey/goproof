# Raw ghost integer typing

The unchanged `reference/integer_bitwise_rejected.gobra` row is a **type
rejection match, not a proof**. Its pinned `ExpectedOutput` metadata names
seven `type_error` lines; the native frontend reports exactly those seven
sites and nothing else. It was not rerun with a JVM.

## Source rule

Pinned Gobra `v26.09` (`d2c5af5`) types unbounded `integer` and untyped
integer constants alike, then rejects a node when:

- a `&`, `|`, `^` or `&^` operand has type `integer` and is not a constant
  expression (`ExprTyping.scala` lines 533-538);
- the operand of unary `^` has that property (lines 362-366);
- the left operand of `<<` or `>>` has that property (lines 545-546 and
  564-565).

A node is checked only when all of its children are well defined
(`BaseTyping.scala`), so `(a & b) | c` reports only the inner operation; two
independent ill-typed siblings each report. Identical messages at one site are
reported once (`Info.scala` line 393). Constant subexpressions such as
`(1 & 3) | (8 >> 1)` fold with the pinned truncated division and arithmetic
right shift and remain accepted.

## Accepted fragment and fail-closed behavior

A snapshot containing the `ghost` keyword takes this path, never the ordinary
raw scalar lowering. Every top-level declaration must be `ghost` and a bare
`decreases`, each on its own line, followed by `pure func` with named
`integer` parameters, one unnamed `integer` result, and a single `return`.
Expressions are parameters, decimal literals, parentheses, unary `+ - ^`, and
binary `+ - * / % & | ^ &^ << >>`.

Everything else is unsupported, including when it appears beside a modeled
rejection: other types, calls, comparisons, imports, comments with
specifications, measures, ghost statements, constant zero divisors, constant
shift counts outside `[0, 512]` (Gobra has separate diagnostics for those),
constants shifted by a variable count, and oversized constants. A well-typed
ghost snapshot is unsupported because no ghost function is lowered to the
prover.

Focused checks are in `internal/nativegobra/front/raw_ghost_test.go` and
`cmd/goproof-parity/constant_test.go`.
