# Raw conditional heap input

Raw `.gobra` input now recognizes the pinned Boolean `?:` contract form and
passes the original clauses and positions to the same heap checker as
annotated Go. The executable body is Go-type-checked; contract extraction
preserves byte offsets and never injects or executes synthetic Go comments.
The raw heap adapter refuses non-heap functions/declarations, body
assertions, raw pure/ghost qualifiers, unsupported statement forms and
permission-bearing ternary arms rather than dropping them. Boolean pointers
are supported in default raw mode; integer cells require `--overflow`
(and use the selected integer width). Checked mode is not assumed silently
for unchecked raw integer contracts.

Independent ordinary cases verify an alias-only write with two half-shares,
reject the same write with distinct pointers, and detect a false alias-arm
postcondition with an alias witness at the original contract site. Checked
raw integer defer controls also prove `6`/`5` conditional final state and
refute an intentionally wrong arm. Refused controls include conditional
requires/resources, malformed ternaries, loops even in dead branches, raw
assertions, detached specs and executable ternaries.

The original untouched `defer-simple-01.gobra` now gets past `?:` at `55:33`.
It is still unsupported: the raw executable type check stops at `68:7`
(`n := 2` redeclares an existing local). The native fragment also does not
model mutable captured scalar locals, dead statements after an explicit
return, or unchecked mathematical integer heap arithmetic. None of those
limits was bypassed to get a match. The unchanged strict inventory remains
18/25 matched, seven unsupported (exit 1).
