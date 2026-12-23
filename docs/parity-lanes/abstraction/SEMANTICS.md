# Abstraction lane: what upstream checks

From reading Gobra v26.09 (`d2c5af5`); nothing here has been run. Paths are
under `src/main/scala/viper/gobra`; `enc` is `translator/encodings`. "Site" is
the line an `ExpectedOutput` annotation names. An id is `error:reason`.

Rules marked **V** are decided in Viper's backends, which are not in the upstream
copies. They are known, not read here. Silver (`f02e701`) settles only this: fold,
unfold and unfolding of an abstract predicate are consistency errors
(`ast/Program.scala:75-95`), the body of `unfolding` must be pure
(`ast/Expression.scala:515`), and an ill-formed predicate body has an error of its
own (`verifier/VerificationError.scala:509`), which Gobra reports as
`predicate_not_well_defined`. `P(e)` is an instance; `p` is its amount, 1 when
omitted.

| Step | Checked, in order | Given up | Gained | Error and site |
|---|---|---|---|---|
| `fold acc(P(e), p)` | `P` has a body, else `type_error`; `p >= 0`; the body at `e`, conjunct by conjunct (**V**) | the body's permissions, each times `p` | `p` of `P(e)` | `fold_error:permission_error` or `:assertion_error`, at the `fold` |
| `unfold acc(P(e), p)` | `P` has a body; `p` of `P(e)` is held (**V**) | `p` of `P(e)` | the body's permissions times `p`, and its facts | `unfold_error:permission_error`, at the `unfold` |
| `unfolding acc(P(e), p) in x` | as `unfold`; `x` is pure; a predicate constructor is a `type_error` | nothing afterwards | the body, while `x` is evaluated | the error of the enclosing statement or contract |
| `i.m(a)`, `i` an interface | `i != nil`; then the interface's `requires` | that `requires` | the interface's `ensures`, never the implementation's | `precondition_error:receiver_is_nil_error`, or `precondition_error:` and the reason, at the call |
| implementation proof | for each method, under the interface's `requires`: the implementation's `requires`, then the interface's `ensures` | as for a method body | nothing for callers | see below |
| `go f(a)`, `go x.m(a)` | `requires` at `a` | that `requires` | nothing, not even `ensures` | `precondition_error:go_call_precondition_error`, at the `go` |
| `c <- v` | some of `c.SendChannel()`; `c.SendGivenPerm()(v)` | `c.SendGivenPerm()(v)` | `c.SendGotPerm()()` | `send_error:permission_error`, at the send |
| `<-c` | some of `c.RecvChannel()`; `c.RecvGivenPerm()()` | `c.RecvGivenPerm()()` | a full `c.RecvChannel()`; if the result is not the zero value, `c.RecvGotPerm()(res)` | `receive_error:permission_error`, at the receive |
| `v, ok := <-c` | as above | as above | a full `c.RecvChannel()`; if `ok`, `c.RecvGotPerm()(v)`; else `c.Closed()` and `v` is zero | as above |

Sources, in the same order:

- fold, unfold, unfolding: `enc/defaults/DefaultPredicateEncoding.scala:112-133`;
  typing `GhostStmtTyping.scala:52` (`wellDefFoldable`) and
  `ExprTyping.scala:577`; ids `reporting/DefaultErrorBackTranslator.scala:140-143`.
- interface call: `enc/interfaces/InterfaceEncoding.scala:94-103` (nil check)
  and `:696-746` (pure methods); `enc/typeless/CallEncoding.scala:65-77`.
- proofs: `InterfaceEncoding.scala:754-873`; generated ones
  `frontend/Desugar.scala:3564-3577`; shape `MiscTyping.scala:45-110`,
  `StmtTyping.scala:488`; missing or doubled ones
  `GhostMemberTyping.scala:167-222`.
- `go`: `CallEncoding.scala:81-120`, `Desugar.scala:1839-1866`.
- channels: `enc/channels/ChannelEncoding.scala:57-96` (receive), `:169-193`
  (send), `:195-250` (receive with `ok`).

## Points that are easy to get wrong

- **Instances have no upper bound (V).** Fields stop at 1, predicates do not.
  Folding twice fails because the body's permission is gone. If the body holds
  no permission, folding twice succeeds and leaves two instances.
- **Arguments are values.** `P(x)` and `P(y)` are one instance when `x == y`.
  A read of `*x` as an argument is taken at the time of the statement.
- **Facts survive in a held instance (V).** `fold` then `unfold`, with some of
  the instance held throughout, gives back the same cell values. If all of it
  was given up in between, only the body's own facts are known.
- **Predicate expressions.** `fold Q{d}(e)` folds `Q` on the merged arguments,
  gives that up, and gains an instance of the constructed value; `unfold` is
  the reverse (`enc/preds/PredEncoding.scala`). The base must be written as a
  constructor: `p := Q{d}; fold p(e)` is a `type_error`.
- **Interface predicates.** `i.P()` is a case split on `i`'s dynamic type over
  the known implementations, then an abstract `unknown` predicate
  (`InterfaceEncoding.scala:510-590`). Folding it on nil or an unknown type is
  a `fold_error:permission_error`, not a type error.
- **Generated proofs.** With no written proof the body is just the call.
  A failure is `generated_implementation_proof:precondition_error` or
  `:postcondition_error`, at the implementing method's declaration, contract
  included. A written proof reports the plain ids: `precondition_error` at the
  call in it. A proof is generated only if every interface predicate has a
  counterpart on the type; otherwise it is a `type_error`.
- **Written proofs** may hold only the one call, `fold`, `unfold`, `assert`,
  `refute`, blocks and returns. `assume`, `inhale`, `exhale` are type errors.
- **`go i.m()` on a nil interface**: `GoMethodCall` instantiates only the
  declared `requires`; I found no nil check on this path. No fixture shows it.
- **A plain receive gains a full `RecvChannel`** though only some is checked
  and none is taken. We must do the same to agree.

## Fixtures

Under `src/test/resources/regressions/features` unless they start with
`issues`. A file may exercise more than its row.

| Rule | Positive | Negative |
|---|---|---|
| fold | `defer/defer-simple-04`, `fractional_permissions/predicates/simple1` | `issues/000164`, `defunc/defunc1`, `defunc/pred-expr-base1` (`fold_error`); `predicates/foldability` (types) |
| unfold | `fractional_permissions/predicates/simple3`, `issues/000489` | `closures/closures-fail6-proofs:151`, the only `unfold_error` in the corpus |
| unfolding | `fractional_permissions/predicates/simple1`, `predicates/predicates-simple1` (its one failure is `assert false`) | `predicates/foldability` (types) |
| interface call | `interfaces/embeddedInterfaces1` (`y6.h()`) | `predicates/mpredicates-nil-receiver`, `issues/000408` (nil receiver) |
| implementation proof | `interfaces/embeddedInterfaces1`, `interfaces/counterStream` | `interfaces/proofGenFail1` (stronger `requires`), `issues/000446` (weaker `ensures`) |
| go | `go_routines/go-routines-closures1` | `go_routines/go-routines1`, `go-routines-closures-fail1`; `go-routines-fail1` (types) |
| send, receive | `channels/channel-simple2`, `channel-simple3` | none: no fixture annotates `send_error` or `receive_error`; `channel-fail5` and `channel-fail6` fail at `Init` |

Unfold without the instance, folding twice, and both channel errors therefore
need controls of our own; upstream cannot confirm those verdicts.
