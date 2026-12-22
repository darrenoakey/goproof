package guard

// Discharged, Refuted, and Undecided are the three solver outcomes a
// verification goal can have. They mirror the solver's own Status values
// (UNSAT, SAT, Unknown). This package must stay import-free so the native
// frontend's verified subset can prove it, so the predicate is stated over
// this plain domain and the production caller maps the real solver.Status
// into it. That mapping lives at the call site in the verifier (see
// PRODUCTION-VERDICT.md) and is the trust boundary this slice does not
// machine-check.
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
	// ORIGINAL UNSAFE ARM: any decided solver answer counts as discharged,
	// so a refutation (SAT) is wrongly treated as a proof.
	discharged = outcome == Discharged || outcome == Refuted
	return discharged
}
