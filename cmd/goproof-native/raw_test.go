package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The contract was committed before the command was written. contract.py runs the
// same cases against a built binary, without any of this code.
const rawContractSHA256 = "ab7168d30c136eb02d98654436cb5bf278a8f77d0b2cc98fcc122d8f891fdc9a"

type rawCase struct {
	Name    string                     `json:"name"`
	Command *[]string                  `json:"command"`
	Args    []string                   `json:"args"`
	Exit    int                        `json:"exit"`
	Names   []string                   `json:"names"`
	Files   map[string]json.RawMessage `json:"files"`
	Errors  *[]struct {
		Kind string `json:"kind"`
		Line int    `json:"line"`
	} `json:"errors"`
	Functions map[string]string `json:"functions"`
	Options   *struct {
		Overflow bool `json:"overflow"`
		Int32    bool `json:"int32"`
	} `json:"options"`
	NoReport bool `json:"no_report"`
}

func (c rawCase) write(t *testing.T, dir string) {
	t.Helper()
	for name, body := range c.Files {
		var text string
		if json.Unmarshal(body, &text) != nil {
			var big struct {
				Repeat, Then string
				Times        int
			}
			if err := json.Unmarshal(body, &big); err != nil {
				t.Fatal(err)
			}
			text = strings.Repeat(big.Repeat, big.Times) + big.Then
		}
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

func TestRawCommandKeepsItsFrozenContract(t *testing.T) {
	data, err := os.ReadFile("../../docs/raw-cli/contract.json")
	if err != nil {
		t.Fatal(err)
	}
	if got := fmt.Sprintf("%x", sha256.Sum256(data)); got != rawContractSHA256 {
		t.Fatalf("contract changed: %s", got)
	}
	var contract struct{ Cases []rawCase }
	if err := json.Unmarshal(data, &contract); err != nil {
		t.Fatal(err)
	}
	if len(contract.Cases) != 160 {
		t.Fatalf("want 160 cases, got %d", len(contract.Cases))
	}
	for _, c := range contract.Cases {
		t.Run(c.Name, func(t *testing.T) {
			dir := t.TempDir()
			c.write(t, dir)
			report := filepath.Join(dir, "report.json")
			args := []string{"raw"}
			if c.Command != nil {
				args = *c.Command
			}
			if !c.NoReport {
				args = append(args, "-report", report)
			}
			for _, a := range c.Args {
				args = append(args, strings.NewReplacer("{tmp}", dir, "{docs}", "../../docs").Replace(a))
			}
			var stdout, stderr bytes.Buffer
			if code := run(args, &stdout, &stderr); code != c.Exit {
				t.Fatalf("exit %d, want %d\n%s%s", code, c.Exit, &stdout, &stderr)
			}
			said := stdout.String() + stderr.String()
			for _, n := range c.Names {
				if !strings.Contains(said, n) {
					t.Errorf("does not name %q: %s", n, said)
				}
			}
			if c.Exit != 0 && strings.Contains(said, "result: proved") {
				t.Errorf("claims a proof: %s", said)
			}
			if c.NoReport {
				return
			}
			var r rawReport
			data, err := os.ReadFile(report)
			if err != nil || json.Unmarshal(data, &r) != nil {
				t.Fatalf("report: %v %s", err, data)
			}
			if want := []string{"proved", "refuted", "undecided"}[c.Exit]; r.Schema != rawSchema || r.Verdict != want || r.ExitCode != c.Exit {
				t.Errorf("report %+v", r)
			}
			if c.Errors != nil {
				left := append([]rawError(nil), r.Errors...)
				for _, want := range *c.Errors {
					found := false
					for i, got := range left {
						if got.Line == want.Line && (got.Kind == want.Kind || strings.HasPrefix(got.Kind, want.Kind+":")) {
							left, found = append(left[:i], left[i+1:]...), true
							break
						}
					}
					if !found {
						t.Errorf("no %s at line %d: %+v", want.Kind, want.Line, r.Errors)
					}
				}
				if len(left) != 0 {
					t.Errorf("unexpected errors %+v", left)
				}
			}
			if c.Functions != nil {
				got := map[string]string{}
				for _, f := range r.Functions {
					got[f.Function] = f.Status
				}
				if fmt.Sprint(got) != fmt.Sprint(c.Functions) {
					t.Errorf("functions %v, want %v", got, c.Functions)
				}
			}
			if c.Options != nil && (r.Options.Overflow != c.Options.Overflow || r.Options.Int32 != c.Options.Int32) {
				t.Errorf("options %+v", r.Options)
			}
		})
	}
}

type brokenWriter struct{}

func (brokenWriter) Write([]byte) (int, error) { return 0, errors.New("no space left") }

func TestRawOutputThatIsLostIsNotAProof(t *testing.T) {
	dir := t.TempDir()
	file, report := filepath.Join(dir, "a.gobra"), filepath.Join(dir, "r.json")
	if err := os.WriteFile(file, []byte("package p\nensures r == x\nfunc f(x int) (r int) { return x }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run([]string{"raw", file}, &stdout, &stderr); code != 0 {
		t.Fatalf("control: %d %s", code, &stderr)
	}
	if code := run([]string{"raw", "-report", report, file}, brokenWriter{}, &stderr); code != 2 {
		t.Fatalf("exit %d", code)
	}
	var r rawReport
	if data, err := os.ReadFile(report); err != nil || json.Unmarshal(data, &r) != nil || r.Verdict != "undecided" || r.ExitCode != 2 {
		t.Fatalf("%v %+v", err, r)
	}
}

func TestRawReportThatIsLostIsNotAProof(t *testing.T) {
	dir := t.TempDir()
	file, taken := filepath.Join(dir, "a.gobra"), filepath.Join(dir, "taken")
	if err := os.WriteFile(file, []byte("package p\nensures r == x\nfunc f(x int) (r int) { return x }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(taken, "full"), 0o755); err != nil { // a directory cannot be replaced
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run([]string{"raw", "-report", taken, file}, &stdout, &stderr); code != 2 || strings.Contains(stdout.String(), "result: proved") || !strings.Contains(stderr.String(), "report") {
		t.Fatalf("exit %d\n%s%s", code, &stdout, &stderr)
	}
}

func TestRawRefutationWithoutVariables(t *testing.T) {
	file := filepath.Join(t.TempDir(), "a.gobra")
	if err := os.WriteFile(file, []byte("package p\nfunc f() {\ndecreases 3\nfor true { }\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if code := run([]string{"raw", file}, &stdout, &stderr); code != 1 || !strings.Contains(stdout.String(), "loop_termination_error") {
		t.Fatalf("exit %d\n%s%s", code, &stdout, &stderr)
	}
}

func TestRawHelp(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := run([]string{"raw", "-help"}, &stdout, &stderr); code != 0 || !strings.Contains(stdout.String(), "exit status") || stderr.Len() != 0 {
		t.Fatalf("exit %d\n%s%s", code, &stdout, &stderr)
	}
}
