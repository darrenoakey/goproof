# Integer heap and deferred permission transfer

The native annotated-Go input now accepts homogeneous `*int`/`*int64` cells,
with checked addition, subtraction and multiplication, comparisons, direct
reads and `old(*p)`. It enumerates nil and alias layouts exactly within its
three-pointer limit, checks positive read and full write permission, and
reports an abstract heap with signed entry values rather than addresses.
Logical postcondition arithmetic is not allowed to wrap: the finite model
must establish its range, or the exact solver must discharge the contract
(or it remains unknown). Arithmetic inside heap requires is still refused.

A straight-line body can call or defer a same-file, directly resolved void
leaf procedure. Pointer identities are immutable; integer values captured at
registration are separate from the callee's invocation-time entry heap.
Before the call, required fractions are aggregated by actual cell (aliases
share one budget), checked and moved out of the caller. The already-verified
restricted callee body runs on that state; only the fractions specified in
its postcondition return. Caller facts use the actual resulting state, not
unproved postcondition assumptions. Deferrals run LIFO. There are no heap
joins or arbitrary pointer addresses in the supported model.

`internal/nativegobra/integer_heap_test.go` checks successful mutation,
registration-time scalar capture, invocation-time `old`, LIFO, failed weak
permissions and duplicate borrowing through aliases, lost ownership, checked
overflow, wrong postconditions, and explicit rejection of conditional resource
contracts. The [conditional heap increment](conditional-heap.md) now forks branch-local
state and admits pure Boolean ternary postconditions in annotated Go. Resource
permissions hidden in conditional arms still are not flattened or assumed.

The unchanged raw upstream `defer-simple-01.gobra` still fails closed at
`55:33`: raw `?:` is not supported. The full fixture also uses raw integer
heap contracts, conditional registration, trailing code after an explicit
return, and mutable scalar locals. Full replay still needs raw heap elaboration, conditional expression parsing
on raw input, typed mutable locals, and checked nonexecution after return.
The unchanged 25-case corpus remains 18 matched, 7 unsupported, exit 1.
