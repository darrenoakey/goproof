// Shapes the named-int guard cannot rewrite faithfully. Each obligation must
// be refused before any prover runs.
package ref

import "time"

// goproof:obligation R-IMPURE-LHS
// @ requires len(xs) > 0
// @ ensures true
func ImpureLHS(xs []time.Duration) {
	xs[first(xs)] += time.Second
}

// goproof:obligation R-FLOAT
// @ ensures true
func FromFloat(f float64) time.Duration { return time.Duration(f) }

// goproof:obligation R-SHADOWED
// @ ensures true
func Shadowed(d time.Duration) time.Duration {
	int64 := 3
	_ = int64
	return d * 2
}

// goproof:obligation R-FIRST
// @ requires len(xs) > 0
// @ ensures r == 0
func first(xs []time.Duration) (r int) { return 0 }
