// The broken one-liner with only "the result is positive" as its contract.
// With unbounded integers (overflow checking off) that contract holds; with Go's
// 64-bit wraparound it does not.
package timeout

import "time"

// goproof:obligation TIMEOUT-POSITIVE
// @ requires seconds > 0
// @ ensures d > 0
func Timeout(seconds int64) (d time.Duration) {
	return time.Duration(seconds) * time.Second
}
