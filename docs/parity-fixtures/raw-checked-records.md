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

The original `overflow_int32.gobra` now lowers. The independently checked
record slice matches eight of its ten pinned overflow sites, including
`rect.area` at `62:9` and `rect.perim` at `67:9`, and proves three original
functions. It is **not** a full fixture match: the composite-argument
arithmetic diagnostic is at `103:29` instead of the pinned `103:20`;
`rect.smallerArea` is blocked by the failed dependency; and `whileCheck`
remains unknown under the current loop-head abstraction. No diagnostic
is relocated, suppressed, or counted as success to mask these gaps.
