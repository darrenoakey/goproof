// Package quota proves Remaining against a TRUSTED contract for Used, which
// reads state the prover cannot see. The proof is only as good as that
// assumption, so goproof lists it in every report.
package quota

// Remaining returns how many units are left under limit.
//
// goproof:obligation QUOTA-REMAINING
// @ requires 0 <= limit
// @ ensures 0 <= r && r <= limit
func Remaining(limit int) (r int) {
	used := Used()
	if used >= limit {
		return 0
	}
	return limit - used
}

// Used reports how many units were consumed so far.
//
// @ ensures 0 <= n
func Used() (n int) {
	return readCounter()
}

// readCounter stands in for external state (a database, a file, another
// service). It has no contract, so goproof never relies on its body.
func readCounter() int { return 3 }
