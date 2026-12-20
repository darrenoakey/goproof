package main

import (
	"bytes"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

func invoke(t *testing.T, want int, args ...string) string {
	t.Helper()
	var out bytes.Buffer
	if code := run(args, &out, &out); code != want {
		t.Fatalf("got exit %d, want %d; command %v:\n%s", code, want, args, &out)
	}
	return out.String()
}

func TestNativeExamples(t *testing.T) {
	base := filepath.Join("..", "..", "examples")
	for _, tc := range []struct {
		path, text string
		code       int
	}{
		{"timeout/fixed", "proved TIMEOUT", 0},
		{"timeout/broken", "counterexample TIMEOUT", 1},
		{"native-ranking", "proved RANK-PAIR", 0},
		{"ranking", "topk.go:27:2: native front: arithmetic, conversions and calls are not supported in loop invariants", 2},
		{"samples/wrong", "counterexample CLAMP", 1},
		{"samples/missing", "missing-obligation", 1},
	} {
		t.Run(tc.path, func(t *testing.T) {
			out := invoke(t, tc.code, "-dir", filepath.Join(base, tc.path))
			if !strings.Contains(out, tc.text) {
				t.Fatalf("missing %q in output:\n%s", tc.text, out)
			}
			if tc.path == "timeout/broken" {
				m := regexp.MustCompile(`seconds = ([0-9]+)`).FindStringSubmatch(out)
				if len(m) != 2 {
					t.Fatalf("no concrete seconds:\n%s", out)
				}
				n, err := strconv.ParseInt(m[1], 10, 64)
				if err != nil || n <= math.MaxInt64/1_000_000_000 {
					t.Fatalf("reported input does not overflow: %s", m[1])
				}
			}
		})
	}
}

func source(t *testing.T, dir, name, data string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0o600); err != nil {
		t.Fatal(err)
	}
}

func fixture(t *testing.T, contract, body string) string {
	t.Helper()
	dir := t.TempDir()
	source(t, dir, "go.mod", "module example.invalid/scalar\n\ngo 1.23.0\n")
	source(t, dir, "REQUIREMENTS.md", "The valve must follow the documented functional rule.\n")
	source(t, dir, "goproof.spec.json", `{"package":"valve","requirements":"REQUIREMENTS.md","obligations":[{"id":"CONTROL","func":"Control","requirement":"Rule"}]}`)
	source(t, dir, "control.go", "package valve\n\n// goproof:obligation CONTROL\n"+contract+"\n"+body+"\n")
	invoke(t, 0, "lock", "-dir", dir)
	return dir
}

func TestUnsignedCheckedAndSignedBoundaries(t *testing.T) {
	for _, tc := range []struct {
		name, contract, body, out string
		status                    int
	}{
		{"unsigned saturating", "// @ ensures out >= x", "func Control(x uint8) (out uint8) { if x == 255 { return x }; return x+1 }", "proved CONTROL", 0},
		{"unsigned overflow", "// @ ensures out >= x", "func Control(x uint8) (out uint8) { return x+1 }", "x = 255", 1},
		{"signed negation", "// @ ensures out >= 0", "func Control(x int8) (out int8) { if x < 0 { return -x }; return x }", "x = -128", 1},
		{"vacuous", "// @ requires x > 0 && x < 0\n// @ ensures false", "func Control(x int8) (out int8) { return x }", "requires clauses have no satisfying input", 2},
		{"exact linear specification beyond finite model", "// @ ensures out < out+1", "func Control(x int8) (out int8) { return x }", "proved CONTROL", 0},
		{"nonlinear specification beyond finite model", "// @ ensures out*out >= 0", "func Control(x int8) (out int8) { return x }", "unknown CONTROL", 2},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, tc.contract, tc.body)
			out := invoke(t, tc.status, "-dir", dir)
			if !strings.Contains(out, tc.out) {
				t.Fatalf("want %q, got: %s", tc.out, out)
			}
		})
	}
}

func TestBuildSelectedImplementationAndAudit(t *testing.T) {
	const contract = "// goproof:obligation CONTROL\n// @ ensures out == x\n"
	const good = "func Control(x int32) (out int32) { return x }\n"
	dir := fixture(t, "// @ ensures out == x", good)
	source(t, dir, "control.go", "//go:build !alternate\n\npackage valve\n\n"+contract+good)
	source(t, dir, "alternate.go", "//go:build alternate\n\npackage valve\n\n"+contract+"func Control(x int32) (out int32) { return 0 }\n")
	invoke(t, 0, "-dir", dir)
	if out := invoke(t, 1, "-dir", dir, "-tags", "alternate"); !strings.Contains(out, "counterexample CONTROL") {
		t.Fatal(out)
	}
	if out := invoke(t, 2, "-dir", dir, "-solve-timeout", "1ns"); !strings.Contains(out, "unknown CONTROL") {
		t.Fatal(out)
	}
	source(t, dir, "control.go", "//go:build !alternate\n\npackage valve\n\n"+strings.Replace(contract, "out == x", "out <= x", 1)+good)
	if out := invoke(t, 1, "-dir", dir); !strings.Contains(out, "spec-drift CONTROL") {
		t.Fatal(out)
	}
}

func TestPinnedGobraOverflowFixtures(t *testing.T) {
	// Scalar cases adapted from Gobra v26.09, CC0 1.0. The upstream harness
	// uses --int32 for a bare int; use explicit widths instead because the
	// native preview covers 64-bit hosts only. See docs/native-parity.md.
	for _, tc := range []struct {
		name, contract, body, output string
		code                         int
	}{
		{"int32 increment", "// @ requires x <= 2147483647\n// @ ensures out == x + 1", "func Control(x int32) (out int32) { return x + 1 }", "x = 2147483647", 1},
		{"int64 increment", "// @ requires x <= 2147483647\n// @ ensures out == x + 1", "func Control(x int64) (out int64) { return x + 1 }", "proved CONTROL", 0},
		{"guarded int8 increment", "// @ ensures x < 127 ==> out == x + 1\n// @ ensures x == 127 ==> out == x", "func Control(x int8) (out int8) { if x < 127 { out = x + 1 } else { out = 127 }; return }", "proved CONTROL", 0},
		{"unsigned conversion", "// @ ensures true", "func Control(x int64) (out uint64) { return uint64(x) }", "integer overflow: conv", 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, tc.contract, tc.body)
			if out := invoke(t, tc.code, "-dir", dir); !strings.Contains(out, tc.output) {
				t.Fatalf("want %q, got: %s", tc.output, out)
			}
		})
	}
}
