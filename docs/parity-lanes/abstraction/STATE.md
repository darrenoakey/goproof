# State statements: what upstream checks

From Gobra v26.09 (`d2c5af5`) and Silver (`f02e701`); nothing has been run. `A` is
an assertion, `P` a condition. Encodings are in
`translator/encodings/typeless/AssertionEncoding.scala:70-215`.

| Statement | Checked | State afterwards | Error, at the statement |
|---|---|---|---|
| `assume A` | nothing | a condition is known; `acc(l, p)` says that at least `p` is held, and adds nothing | none |
| `inhale A` | nothing | gains the permissions, knows the conditions | none |
| `exhale A` | `A` | loses the permissions | `exhale_error:permission_error`, `:assertion_error` |
| `refute A` | on some path to it, `A` can fail | unchanged | `refute_error:refutation_true_error` |
| `assert P by contra { L }` | after `L`, run where `P` is false, a contradiction | `P` is known; nothing of `L` | `assert_by_error:assert_by_contra_body_error` |
| `assert P by { L }` | not supported: a `type_error` | | |
| `asserting A in e` | `A` | unchanged | the error of the statement around it |
| `old[L](e)` | that `e` had a value at `L` | unchanged | the error of the statement around it |

- **`assume` with permissions** is rewritten to conditions on what is held
  (`ast/utility/ImpureAssumeRewriter.scala`), so `assume acc(p)` twice is no
  contradiction, and `inhale acc(p)` with `acc(p)` held is one
  (`assume/assume-simple-01`). Several accesses in one `assume` add up; only one
  is lowered. The rewriting drops the source of the statement, so an operand
  without a value gives an error that Gobra cannot place: undecided.
- **`refute`** (`plugin/standard/refute/RefutePlugin.scala`) becomes an `assert`
  on a branch of its own, and is an error if that `assert` never fails. So one
  failing path is enough, also if it fails for lack of permission, and a `refute`
  that no execution reaches is an error. A failing precondition of a function in
  `A` is not a failure of the `assert`, and stays an error.
- **`old[L](x)`** of a variable that is not shared is its value now. Only the heap
  is the one at `L` (`issues/000039`). A label inside a loop is known on the path
  that passed it, not after the next loop head.
- **`by contra`** is `if (!P) { L; assert false }`, so an operand without a value
  is a `conditional_error`.
