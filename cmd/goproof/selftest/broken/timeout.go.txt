// Package timeout converts a caller-supplied timeout in seconds to a
// time.Duration. This version is the natural one-liner, and it is wrong.
package timeout

import "time"

// MaxSeconds is the largest whole number of seconds a time.Duration holds.
const MaxSeconds = 9223372036

// Timeout returns the duration of a request timeout given in seconds.
//
// goproof:obligation TIMEOUT
// @ requires seconds > 0
// @ ensures d > 0
// @ ensures seconds <= MaxSeconds ==> d == time.Duration(seconds) * time.Second
// @ ensures seconds > MaxSeconds ==> d == MaxSeconds * time.Second
func Timeout(seconds int64) (d time.Duration) {
	return time.Duration(seconds) * time.Second
}
