package nativegobra

import (
	"testing"

	"github.com/darrenoakey/goproof/internal/guard"
	"github.com/darrenoakey/goproof/solver"
)

// The mapping decision is proved in internal/guard. This pins the part that
// is not: the comparisons against the real solver constants.
func TestSolverOutcomeRealStatus(t *testing.T) {
	var zero solver.Status
	for _, test := range []struct {
		status     solver.Status
		outcome    int
		discharged bool
	}{
		{solver.UNSAT, guard.Discharged, true},
		{solver.SAT, guard.Refuted, false},
		{solver.Unknown, guard.Undecided, false},
		{zero, guard.Undecided, false},
		{"UNKNOWN", guard.Undecided, false},
		{"unsat", guard.Undecided, false},
		{"UNSAT ", guard.Undecided, false},
		{"timeout", guard.Undecided, false},
	} {
		got := solverOutcome(test.status)
		if got != test.outcome || guard.GoalDecision(got) != test.discharged {
			t.Errorf("status %q: outcome %d discharged %v, want %d %v", string(test.status), got, guard.GoalDecision(got), test.outcome, test.discharged)
		}
	}
}
