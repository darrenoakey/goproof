package guard

// Discharged, Refuted, and Undecided are the three solver outcomes a
// verification goal can have. They mirror the solver's own Status values
// (UNSAT, SAT, Unknown). This package must stay import-free so the native
// frontend's verified subset can prove it, so both predicates are stated over
// plain scalars. SolverOutcome decides the mapping; the production caller
// supplies only the two equality tests against the real solver constants.
const (
	Discharged = 1
	Refuted    = 2
	Undecided  = 0
)

// GoalDecision reports whether a solver outcome discharges ONE verification
// goal. A goal is discharged only when the solver returned UNSAT for its
// violation. A refutation (SAT) or an undecided result (Unknown: limit,
// error, or no decision) is NOT a proof. The verifier's goal loop calls this
// function and reports "proved" only when every goal is discharged, so it is
// the gate that keeps unknown/unsupported from passing.
//
// The contract is frozen: proved against the real fixed source, refuted
// against the original unsafe arm and a mutation. See
// selfverify/PRODUCTION-VERDICT.md.
//
// goproof:obligation GUARD-VERDICT-DISCHARGED
// @ requires true
// @ ensures outcome == Discharged ==> discharged
// @ ensures outcome == Refuted ==> !discharged
// @ ensures outcome == Undecided ==> !discharged
// @ ensures discharged ==> outcome == Discharged
func GoalDecision(outcome int) (discharged bool) {
	discharged = outcome == Discharged
	return discharged
}

// SolverOutcome maps the solver's answer into the three-value domain. The
// arguments are whether the solver status equals UNSAT and equals SAT. Only
// an unambiguous answer is decided: neither (Unknown, or any unrecognised
// status) and both (contradictory) are Undecided, so the mapping fails
// closed, and a refutation can never be reported as a discharge.
//
// goproof:obligation GUARD-STATUS-MAPPING
// @ requires true
// @ ensures unsat && !sat ==> outcome == Discharged
// @ ensures sat && !unsat ==> outcome == Refuted
// @ ensures !unsat && !sat ==> outcome == Undecided
// @ ensures unsat && sat ==> outcome == Undecided
func SolverOutcome(unsat, sat bool) (outcome int) {
	outcome = Undecided
	if unsat && !sat {
		outcome = Discharged
	}
	if sat && !unsat {
		outcome = Undecided
	}
	return outcome
}
