# Checked raw record methods

The checked frontend lowers declared integer record fields as independent
by-value bindings. It supports checked full record literals, reads, and
restricted value-receiver methods. A direct single-expression method can
be inlined at its actual arguments without trusting a summary. The checked
body is separately required as a dependency; recursive inlining, pointer
receivers, field mutation, and unsupported effects are refused. A failing
inlined obligation blocks the caller; a later caller goal is not checked
as a concrete continuation on wrapped values. Boolean short-circuit paths
retain their guards at the call site.

The original `overflow_int32.gobra` lowers. Nine of its ten pinned overflow
sites now agree, including `rect.area` at `62:9`, `rect.perim` at `67:9`, and
the composite argument at `103:20`. The verifier still does not count the
whole fixture as matched. The [replay follow-up](record-replay.md) documents
the two non-proofs and upstream-vs-native distinction.
