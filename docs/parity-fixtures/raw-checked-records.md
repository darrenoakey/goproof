# Checked raw record methods

The checked frontend lowers declared integer record fields as independent
by-value bindings. It supports checked full record literals, reads, and
value-receiver methods. A method call is verified **modularly at the
declared boundary**, as upstream Gobra verifies it: the caller sees only
the callee's declared `requires` (checked at the call site as the caller's
own goals) and `ensures` (assumed on that path for a fresh call result). A
contract-free method has the empty contract. No callee body term, and no
arithmetic fact about the callee's result, is lowered into the caller; the
earlier single-return inlining is removed. Receiver and argument
expressions are still checked at the call site in source order, so a
record-literal argument reports at its opening brace. Recursive calls,
loops in caller or callee, pointer receivers, field mutation, non-literal
record arguments and unsupported effects are refused. Methods are admitted
only in checked raw source.

The callee's body is a separately proved dependency. Its failure blocks the
caller: status `unknown`, `BlockedBy` naming the callee, no witness of the
caller's own. When every goal of the caller is proved, and by construction
none contains a callee body term, `Outcome.CallerObligations` records that
as `proved-under-callee-contracts` with the discharged count and callee
names. This is conditional evidence carried on a blocked outcome. It is
never a proof, never satisfies a gate by itself, and says nothing about
the callee. A modular caller has a default postcondition obligation at each
return, so its own goal count is never zero; that goal is discharged
vacuously if a callee's declared `ensures` is inconsistent, which the
callee's own postcondition proof reports. Replay of this evidence in the
comparator is a separate change; until then the fixture stays unmatched.

The original `overflow_int32.gobra` lowers. Nine of its ten pinned overflow
sites now agree, including `rect.area` at `62:9`, `rect.perim` at `67:9`, and
the composite argument at `103:20`. The verifier still does not count the
whole fixture as matched. The [replay follow-up](record-replay.md) documents
the two non-proofs and upstream-vs-native distinction.
