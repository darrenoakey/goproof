# Universal obligations over raw record values

This fragment uses Gobra v26.09's unchecked mathematical integers: each
field of a by-value record with named `int` fields is a separate, arbitrary
integer. A supported `assert forall v T :: E` is proved by refuting `E`
with fresh inputs for the bound scalar or record. The translation preserves
original assertion locations. A model is replayed with exact integer
values and is explicitly a mathematical model, not a concrete Go input.

A **closed** universal `requires` is discharged separately before the body.
A replayed false instance means the entry is infeasible. The caller receives
an explicit non-proof, never a successful proof of a vacuous body. The
supported explicit trigger is one group of distinct field selections of
the bound record. Triggers do not become assumptions; for this fragment,
the proof directly quantifies all valuations rather than emulating search
heuristics. Open preconditions, nested quantifiers, resource triggers,
pointers and non-linear symbolic formulas fail closed.

The unchanged `forall-simple2.gobra` has two distinct outcomes:

- `test1` stays a non-match: the closed `forall p Point :: p.x < p.y`
  precondition at line 11 is false; both source clauses are validated, but
  no body is verified by assuming the impossible entry. The independent
  model records the bound fields.
- `test2` checks and proves the complete universal interval assertion at
  line 16. Independent mutated tests check a false implication and a
  false triggered precondition, and reject unmodeled terms.

Neither the fixture's expected success verdict nor non-vacuity policy is
changed. This is not general quantifier, trigger or upstream suite parity.
