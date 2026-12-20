package main

import (
	"strings"
	"testing"
)

func TestNativeDoctorAndVersionWithoutToolchainPath(t *testing.T) {
	t.Setenv("PATH", t.TempDir())
	out := invoke(t, 0, "doctor")
	for _, line := range []string{"safe     proved", "wrong    counterexample", "exact    proved", "unknown  unknown", "not a Gobra parity test"} {
		if !strings.Contains(out, line) {
			t.Fatalf("missing %q in %s", line, out)
		}
	}
	if out := invoke(t, 0, "version"); !strings.Contains(out, "JVM: no; external solver: no; fallback: none") {
		t.Fatal(out)
	}
	invoke(t, 2, "doctor", "-toolchain", "fallback.json")
}
