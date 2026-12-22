# Unreleased all-Go compatibility work

This is an internal verifier/solver development branch. Use the public
README's explicit preview pin if you need a published package. These commits
neither update a release nor initialize the historical verifier.

Run `scripts/check-native-development.sh` for the pure-Go test gate. Add
`--strict` to run the pinned compatibility matrix and obtain its real exit
status and JSON output. The tool exits 0 for all 25 included ordinary-functional rows. Conditional
method judgments and checked loop-head witnesses remain labeled separately
from unconditional verification. The matrix is not the
entire upstream suite. A matching adapted case is evidence for its stated
subset; it does not clear the raw original's compatibility gate.

The current narrow solver includes finite bit-vectors, mathematical integer
differences and linear inequalities, ground uninterpreted functions,
combined ground UF/integer equality, and a limited universal equality
fragment. The actual Go frontend uses exact linear arithmetic, scalar
induction, direct acyclic calls and a small alias-aware Boolean-cell heap.
The full GoProof wrapper, raw Gobra grammar, Viper heap and fractional
predicate framing, collection/quantifier axioms and Silicon/Carbon
configuration remain open. On matched raw assertion rows, the diagnosis
matches; it does not establish alternative backend parity.

Historical pinned Silicon stages require more than the implemented SMT-LIB
fragment. Identify and check the needed combination of exact theories,
trigger instantiation and heap encodings from the pinned functional corpus
before deciding whether unrelated Z3 components are necessary. No current
result justifies presenting this branch as a drop-in Z3 or Gobra replacement.

The latest slice accepts raw package-level integer constants and folds
constant bitwise operations using checked Go semantic information. The proof
checker still checks raw assertions; a failed constant assertion is not
accepted merely because it type-checks. Unchecked integer arithmetic and ghost `integer` proofs remain unsupported;
only the [ghost `integer` bitwise/shift rejection](raw-ghost-integer.md) is checked. A separate
unchecked straight-line fragment keeps dynamic bitwise results as uninterpreted
mathematical integers. It supports selected local assignments and equality
assertions without saying that their abstract refutations are concrete Go bugs.
Shifts require a known count and emit an explicit nonnegative obligation.

The checked scalar frontend now lowers `+=`, `-=`, `*=`, `/=`, and `%=`
using the same obligations as their binary equivalents, including nonzero
divisors, signed division overflow and independent multi-return subexpressions.
This verifies executable portions of the `overflow_int32.gobra` test through
separate regressions; the unmodified fixture still needs methods, pure/abstract
functions and richer raw loop/call handling, so it is not counted as a match.

The raw scanner now accepts ordinary block comments, but not source-position
directives or block annotations. For checked raw `requires`, a direct
comparison between a narrow integer name and a literal can use a
value-preserving widening conversion, e.g. `x <= 250` with `x int8`. This
lets the scalar part of `subexpression_overflow.gobra` reach the proof
engine instead of failing Go's narrower literal typing. A regression proves
the safe range and rejects the overflowing intermediate multiplication. The
unchanged complete fixtures are still refused at unsupported pure/aggregate
constructs; neither is counted as matched.

Checked raw `pure func` is supported for one scalar, side-effect-free return
expression. Guarded and overflowing `int8` pure-body controls pass and fail
respectively. In the complete `overflow_int32` original the scanner now
reaches the record declaration at line 55. Even without that record, the
bodyless pure declaration is still refused. This is progress within the
fixture, not an additional matched row.
