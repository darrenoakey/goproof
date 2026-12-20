# Raw conditional heap input

Raw `.gobra` input now recognizes the pinned Boolean `?:` contract form and
passes the original clauses and positions to the same heap checker as
annotated Go. The executable body is Go-type-checked; contract extraction
preserves byte offsets and never injects or executes synthetic Go comments.
The raw heap adapter refuses non-heap functions/declarations, body
assertions, raw pure/ghost qualifiers, unsupported statement forms and
permission-bearing ternary arms rather than dropping them. Boolean pointers
are supported in default raw mode. The [mathematical heap increment](raw-heap-math.md)
now distinguishes mathematical raw integer behavior from checked mode and
its selected integer width, instead of assuming checked overflow silently.

Independent ordinary cases verify an alias-only write with two half-shares,
reject the same write with distinct pointers, and detect a false alias-arm
postcondition with an alias witness at the original contract site. Checked
raw integer defer controls also prove `6`/`5` conditional final state and
refute an intentionally wrong arm. Refused controls include conditional
requires/resources, malformed ternaries, loops even in dead branches, raw
assertions, detached specs and executable ternaries.

The [raw lexical scope increment](raw-heap-scope.md) also removes the former
`68:7` Go-typing blocker without changing the original fixture. The complete
fixture is still outside the checked heap fragment. The unchanged strict
inventory remains 18/25 matched, seven unsupported (exit 1).
