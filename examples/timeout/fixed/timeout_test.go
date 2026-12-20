package timeout

import (
	"testing"
	"time"
)

// An ordinary unit test for the same requirements. The broken version
// passes the first case and fails the second: 18446744074 s wraps around to
// 290.448384ms.
func TestTimeout(t *testing.T) {
	if got := Timeout(30); got != 30*time.Second {
		t.Errorf("Timeout(30) = %v", got)
	}
	if got := Timeout(18446744074); got != MaxSeconds*time.Second {
		t.Errorf("Timeout(18446744074) = %v, want %v", got, MaxSeconds*time.Second)
	}
}
