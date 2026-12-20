# Unreleased all-Go compatibility work

This is an internal verifier/solver development branch. Use the public
README's explicit preview pin if you need a published package. These commits
neither update a release nor initialize the historical verifier.

Run `scripts/check-native-development.sh` for the pure-Go test gate. Add
`--strict` to run the pinned compatibility matrix and obtain its real exit
status and JSON output. The tool still exits 1: 15 of the 25 included
ordinary-functional rows match and 10 are unsupported. The matrix is not the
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
accepted merely because it type-checks. An unchecked numeric body, dynamic
bitwise operator, ghost `integer`, or other unsupported raw construct still
does not inherit this support.
