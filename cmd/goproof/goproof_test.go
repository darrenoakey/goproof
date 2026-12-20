package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// These tests drive the real pinned toolchain that `goproof setup` installs;
// nothing is mocked. They use the default toolchain home, or the directory in
// the test-harness variable GOPROOF_TEST_HOME, and fail (never skip) when the
// toolchain is not installed there.
func testHome(t *testing.T) string {
	t.Helper()
	home := os.Getenv("GOPROOF_TEST_HOME")
	if home == "" {
		var err error
		if home, err = defaultHome(); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := verifyInstalled(home); err != nil {
		t.Fatalf("%v (run `go run ./cmd/goproof setup` first)", err)
	}
	return home
}

// copyRanking copies the top-k ranking test module into a fresh directory.
func copyRanking(t *testing.T) string {
	t.Helper()
	src := filepath.Join("testdata", "ranking")
	dst := t.TempDir()
	err := filepath.Walk(src, func(p string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, p)
		if info.IsDir() {
			return os.MkdirAll(filepath.Join(dst, rel), 0o755)
		}
		data, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dst, rel), data, 0o644)
	})
	if err != nil {
		t.Fatal(err)
	}
	return filepath.Join(dst, "topk")
}

func editFile(t *testing.T, path, old, new string) {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Contains(data, []byte(old)) {
		t.Fatalf("%s does not contain %q", path, old)
	}
	if err := os.WriteFile(path, bytes.Replace(data, []byte(old), []byte(new), 1), 0o644); err != nil {
		t.Fatal(err)
	}
}

type outcome struct {
	code   int
	out    string
	report Report
}

func goproof(t *testing.T, args ...string) outcome {
	t.Helper()
	rp := filepath.Join(t.TempDir(), "report.json")
	var out, errb bytes.Buffer
	code := run(append(args, "-report", rp), &out, &errb)
	o := outcome{code: code, out: out.String() + errb.String()}
	if data, err := os.ReadFile(rp); err == nil {
		if err := json.Unmarshal(data, &o.report); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("goproof %s -> %d\n%s", strings.Join(args, " "), code, o.out)
	return o
}

func (o outcome) result(t *testing.T, id string) *Result {
	t.Helper()
	for _, r := range o.report.Results {
		if r.ID == id {
			return r
		}
	}
	t.Fatalf("no result for %s", id)
	return nil
}

func hasFinding(o outcome, kind, id string) bool {
	for _, f := range o.report.Findings {
		if f.Kind == kind && (id == "" || f.ID == id) {
			return true
		}
	}
	return false
}

func TestRankingProvesThenReusesPerObligationCache(t *testing.T) {
	t.Parallel()
	home, dir, cache := testHome(t), copyRanking(t), t.TempDir()
	cold := goproof(t, "gate", "-dir", dir, "-home", home, "-cache", cache)
	if cold.code != 0 || cold.report.Verdict != "proved" || cold.report.Timing.CacheMisses != 2 {
		t.Fatalf("cold run: code=%d verdict=%s misses=%d", cold.code, cold.report.Verdict, cold.report.Timing.CacheMisses)
	}
	if cold.report.Build == nil || !cold.report.Build.OK {
		t.Fatal("go build did not run alongside the proof, or failed")
	}

	warm := goproof(t, "check", "-dir", dir, "-home", home, "-cache", cache)
	if warm.code != 0 || warm.report.Timing.CacheHits != 2 || warm.report.Timing.ProveSeconds != 0 {
		t.Fatalf("warm run must be all hits with no prover: %+v", warm.report.Timing)
	}

	// Editing only argmax's body re-proves argmax; Rank depends on argmax's
	// contract, not its body, so Rank stays a cache hit.
	editFile(t, filepath.Join(dir, "topk.go"), "\tbest = r\n", "\tbest = r + 0\n")
	partial := goproof(t, "check", "-dir", dir, "-home", home, "-cache", cache)
	if partial.code != 0 || partial.result(t, "TOPK-RANK").Cache != "hit" || partial.result(t, "TOPK-ARGMAX").Cache != "miss" ||
		partial.result(t, "TOPK-ARGMAX").Status != "proved" {
		t.Fatalf("expected only TOPK-ARGMAX re-proved: %+v", partial.report.Results)
	}
}

func TestWrongCandidateIsNotProvedAndOnlyItsObligationFails(t *testing.T) {
	t.Parallel()
	home, dir := testHome(t), copyRanking(t)
	// A plausible bug: the scan keeps the lowest score instead of the highest.
	editFile(t, filepath.Join(dir, "topk.go"), "if s[order[q]] > s[order[best]] {", "if s[order[q]] < s[order[best]] {")
	o := goproof(t, "check", "-dir", dir, "-home", home)
	if o.code != 1 || o.report.Verdict != "not-proved" {
		t.Fatalf("wrong candidate must fail enforce mode: code=%d verdict=%s", o.code, o.report.Verdict)
	}
	am := o.result(t, "TOPK-ARGMAX")
	if am.Status != "not-proved" || !strings.HasPrefix(am.Reason, "verification") || len(am.Messages) == 0 {
		t.Fatalf("argmax: %+v", am)
	}
	if r := o.result(t, "TOPK-RANK"); r.Status != "proved" {
		t.Fatalf("Rank is proved modularly against argmax's contract, got %+v", r)
	}
	// Report mode records the same verdict without failing the command.
	rep := goproof(t, "check", "-dir", dir, "-home", home, "-mode", "report", "-precision", "audit")
	if rep.code != 0 {
		t.Fatalf("report mode must not fail the command: %d", rep.code)
	}
}

func TestMissingObligationFailsBeforeProving(t *testing.T) {
	t.Parallel()
	dir := copyRanking(t)
	editFile(t, filepath.Join(dir, "topk.go"), "// goproof:obligation TOPK-ARGMAX\n", "")
	o := goproof(t, "check", "-dir", dir, "-toolchain", "/nonexistent-toolchain.json")
	if o.code != 1 || !hasFinding(o, "missing-obligation", "TOPK-ARGMAX") || o.report.Verdict != "audit-failed" {
		t.Fatalf("code=%d findings=%+v", o.code, o.report.Findings)
	}
	for _, r := range o.report.Results {
		if r.Status == "proved" {
			t.Fatalf("%s reported proved despite audit failure", r.ID)
		}
	}
}

func TestObligationOutsideBuildSelectionIsMissing(t *testing.T) {
	t.Parallel()
	dir := copyRanking(t)
	editFile(t, filepath.Join(dir, "topk.go"), "package topk\n", "//go:build goproof_never\n\npackage topk\n")
	if err := os.WriteFile(filepath.Join(dir, "other.go"), []byte("package topk\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	o := goproof(t, "check", "-dir", dir, "-precision", "audit")
	if o.code != 1 || !hasFinding(o, "missing-obligation", "TOPK-RANK") || !hasFinding(o, "missing-obligation", "TOPK-ARGMAX") {
		t.Fatalf("code=%d findings=%+v", o.code, o.report.Findings)
	}
	// The same file is selected, and the audit passes, once its tag is set.
	tagged := goproof(t, "check", "-dir", dir, "-precision", "audit", "-tags", "goproof_never")
	if len(tagged.report.Findings) != 0 {
		t.Fatalf("with the tag the obligations exist: %+v", tagged.report.Findings)
	}
}

func TestContractEditNeedsRelock(t *testing.T) {
	t.Parallel()
	dir := copyRanking(t)
	editFile(t, filepath.Join(dir, "topk.go"), "// @ requires 0 <= k && k <= len(s)", "// @ requires 0 <= k && k <= len(s) && len(s) > 0")
	o := goproof(t, "check", "-dir", dir, "-precision", "audit")
	if o.code != 1 || !hasFinding(o, "spec-drift", "TOPK-RANK") {
		t.Fatalf("code=%d findings=%+v", o.code, o.report.Findings)
	}
	editFile(t, filepath.Join(dir, "REQUIREMENTS.md"), "R4.", "R4. (edited)")
	o = goproof(t, "check", "-dir", dir, "-precision", "audit")
	if !hasFinding(o, "requirements-drift", "") {
		t.Fatalf("requirements edit not detected: %+v", o.report.Findings)
	}
}

func TestUnregisteredContractIsAFinding(t *testing.T) {
	t.Parallel()
	dir := copyRanking(t)
	extra := "package topk\n\n// @ ensures r >= 0\nfunc Zero() (r int) { return 0 }\n"
	if err := os.WriteFile(filepath.Join(dir, "extra.go"), []byte(extra), 0o644); err != nil {
		t.Fatal(err)
	}
	o := goproof(t, "check", "-dir", dir, "-precision", "audit")
	if o.code != 1 || !hasFinding(o, "unregistered-contract", "") {
		t.Fatalf("code=%d findings=%+v", o.code, o.report.Findings)
	}
}

func TestCallIntoUnspecifiedCodeFailsClosed(t *testing.T) {
	t.Parallel()
	home, dir := testHome(t), copyRanking(t)
	// argmax now delegates to a helper that has no contract. The helper is
	// not trusted silently: staging removes it, so the proof cannot pass.
	editFile(t, filepath.Join(dir, "topk.go"), "\tbest = r\n", "\tbest = pick(r)\n")
	if err := os.WriteFile(filepath.Join(dir, "helper.go"), []byte("package topk\n\nfunc pick(r int) int { return r }\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	o := goproof(t, "check", "-dir", dir, "-home", home)
	if r := o.result(t, "TOPK-ARGMAX"); r.Status == "proved" || o.code != 1 {
		t.Fatalf("call into unspecified code was proved: %+v", r)
	}
}

func TestDeadlineIsNeverAProofAndNeverCached(t *testing.T) {
	t.Parallel()
	home, dir, cache := testHome(t), copyRanking(t), t.TempDir()
	o := goproof(t, "check", "-dir", dir, "-home", home, "-cache", cache, "-deadline", "2s")
	if o.code != 1 {
		t.Fatalf("deadline run must fail enforce mode, got %d", o.code)
	}
	for _, r := range o.report.Results {
		if r.Status != "timeout" {
			t.Fatalf("%s: want timeout, got %s (%s)", r.ID, r.Status, r.Reason)
		}
	}
	if entries, _ := os.ReadDir(cache); len(entries) != 0 {
		t.Fatalf("timeout wrote %d cache entries", len(entries))
	}
}

func TestBackpressureDefersInsteadOfRunning(t *testing.T) {
	t.Parallel()
	home, dir := testHome(t), copyRanking(t)
	o := goproof(t, "check", "-dir", dir, "-home", home, "-max-load-per-cpu", "0.000001", "-mode", "report")
	if o.code != 0 {
		t.Fatalf("report mode exit %d", o.code)
	}
	for _, r := range o.report.Results {
		if r.Status != "deferred" {
			t.Fatalf("%s: want deferred, got %s", r.ID, r.Status)
		}
	}
}

func TestStagingKeepsLineNumbersAndStripsOtherBodies(t *testing.T) {
	t.Parallel()
	dir := copyRanking(t)
	src, err := LoadSource(dir, Target{GOOS: "darwin", GOARCH: "arm64"})
	if err != nil {
		t.Fatal(err)
	}
	m, err := LoadManifest(filepath.Join(dir, "goproof.spec.json"))
	if err != nil {
		t.Fatal(err)
	}
	stagedAll, _, err := StageObligation(src, m, "Rank", nil)
	if err != nil {
		t.Fatal(err)
	}
	staged := stagedAll["topk.go"]
	orig := src.Files["topk.go"]
	if bytes.Count(staged, []byte("\n")) != bytes.Count(orig, []byte("\n")) {
		t.Fatal("staging changed the line count")
	}
	if !bytes.Contains(staged, []byte("argmax(s, order, r)")) || bytes.Contains(staged, []byte("best = q")) {
		t.Fatal("target body must stay and the other obligation's body must be stripped")
	}
	if !bytes.Contains(staged, []byte("// @ ensures r <= best && best < len(order)")) {
		t.Fatal("the stripped function's contract must remain")
	}
}
