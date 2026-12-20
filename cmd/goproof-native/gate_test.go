package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/gateinput"
)

const (
	identity = "// @ ensures out == x"
	passBody = "func Control(x int32) (out int32) { return x }"
)

// readReport decodes a report and also returns the raw JSON text.
func readReport(t *testing.T, path string) (*Report, string) {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var r Report
	if err := json.Unmarshal(data, &r); err != nil {
		t.Fatalf("report is not JSON: %v\n%s", err, data)
	}
	if r.ExitCode != 0 && r.Verdict == "proved" {
		t.Fatalf("proved verdict with nonzero exit: %s", data)
	}
	return &r, string(data)
}

func reportPath(t *testing.T) string { return filepath.Join(t.TempDir(), "report.json") }

func TestGateReportsProvedSnapshot(t *testing.T) {
	dir := fixture(t, identity, passBody)
	rp := reportPath(t)
	out := invoke(t, 0, "gate", "-dir", dir, "-report", rp)
	if !strings.Contains(out, "proved CONTROL") || !strings.Contains(out, "build ok=true") {
		t.Fatal(out)
	}
	r, raw := readReport(t, rp)
	if r.Schema != reportSchema || r.Tool != "goproof-native" || r.Command != "gate" || r.Verdict != "proved" || r.ExitCode != 0 {
		t.Fatalf("header: %s", raw)
	}
	if r.Backend.JVM || r.Backend.Fallback != "none" || r.Backend.GoVersion != runtime.Version() || r.Precision != "full" || r.Mode != "enforce" {
		t.Fatalf("backend must be explicit native with no fallback: %s", raw)
	}
	if r.Target.GOOS != runtime.GOOS || r.Target.GOARCH != runtime.GOARCH || r.Package != "valve" {
		t.Fatalf("target: %s", raw)
	}
	if r.Build == nil || !r.Build.OK || !r.Build.SnapshotOverlay || !strings.Contains(strings.Join(r.Build.Command, " "), "-overlay") {
		t.Fatalf("build: %s", raw)
	}
	if len(r.Results) != 1 || r.Results[0].Status != "proved" || r.Results[0].ID != "CONTROL" || !strings.HasPrefix(r.Results[0].Position, "control.go:") {
		t.Fatalf("results: %s", raw)
	}
	if len(r.Boundaries) != len(Boundaries) || !strings.Contains(raw, `"findings": []`) || !strings.Contains(raw, `"assumptions": []`) {
		t.Fatalf("boundaries and empty lists must be explicit: %s", raw)
	}
	s := r.Snapshot
	want, err := fileDigest(filepath.Join(dir, "control.go"))
	if err != nil {
		t.Fatal(err)
	}
	manifest, _ := fileDigest(filepath.Join(dir, "goproof.spec.json"))
	requirements, _ := fileDigest(filepath.Join(dir, "REQUIREMENTS.md"))
	if s == nil || len(s.Files) != 1 || s.Files[0] != (SnapshotFile{"control.go", want}) || s.ManifestSHA256 != manifest || s.RequirementsSHA256 != requirements || !s.UnchangedAfterRun {
		t.Fatalf("snapshot: %s", raw)
	}

	// Bare and explicit check keep the historical text and omit the build.
	bare := invoke(t, 0, "-dir", dir, "-report", rp)
	if r, raw := readReport(t, rp); r.Command != "check" || r.Build != nil || r.Verdict != "proved" || strings.Contains(raw, `"build"`) {
		t.Fatalf("check report: %s", raw)
	}
	if explicit := invoke(t, 0, "check", "-dir", dir); explicit != bare || strings.Contains(bare, "build ok") {
		t.Fatalf("check output changed:\n%s\n%s", bare, explicit)
	}
}

func TestGateBuildFailureIsNeverSoftened(t *testing.T) {
	// A main package missing func main type-checks, but fails the real build.
	dir := fixture(t, identity, passBody)
	source(t, dir, "control.go", "package main\n\n// goproof:obligation CONTROL\n"+identity+"\n"+passBody+"\n")
	manifest := filepath.Join(dir, "goproof.spec.json")
	data, err := os.ReadFile(manifest)
	if err != nil {
		t.Fatal(err)
	}
	source(t, dir, "goproof.spec.json", strings.Replace(string(data), `"valve"`, `"main"`, 1))
	const missing = "function main is undeclared"
	invoke(t, 0, "-dir", dir)
	rp := reportPath(t)
	out := invoke(t, 1, "gate", "-dir", dir, "-report", rp)
	if !strings.Contains(out, "proved CONTROL") || !strings.Contains(out, "build ok=false") || !strings.Contains(out, missing) {
		t.Fatal(out)
	}
	r, raw := readReport(t, rp)
	if r.Verdict != "build-failed" || r.ExitCode != 1 || r.Build == nil || r.Build.OK || !strings.Contains(r.Build.Output, missing) {
		t.Fatal(raw)
	}
}

func TestCheckUsesModuleLanguageVersion(t *testing.T) {
	dir := fixture(t, identity, "func Control(x int32) (out int32) { return x + 0_0 }")
	source(t, dir, "go.mod", "module example.invalid/scalar\n\ngo 1.12\n")
	if out := invoke(t, 2, "check", "-dir", dir); !strings.Contains(out, "requires go1.13") {
		t.Fatal(out)
	}
}

func TestReportMustNotOverwriteProofInput(t *testing.T) {
	dir := fixture(t, identity, passBody)
	for _, file := range []string{"goproof.spec.json", "control.go", "REQUIREMENTS.md", "go.mod"} {
		path := filepath.Join(dir, file)
		before, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if out := invoke(t, 2, "-dir", dir, "-report", path); !strings.Contains(out, "overlaps proof input") {
			t.Fatal(out)
		}
		after, err := os.ReadFile(path)
		if err != nil || !bytes.Equal(before, after) {
			t.Fatalf("overwrote %s: %v", path, err)
		}
	}
}

func TestGateUsesProofBuildSelection(t *testing.T) {
	const contract = "// goproof:obligation CONTROL\n" + identity + "\n"
	dir := fixture(t, identity, passBody)
	source(t, dir, "control.go", "//go:build !alternate\n\npackage valve\n\n"+contract+passBody+"\n")
	source(t, dir, "alternate.go", "//go:build alternate\n\npackage valve\n\n"+contract+"func Control(x int32) (out int32) { return 0 }\n")
	invoke(t, 0, "gate", "-dir", dir)

	rp := reportPath(t)
	out := invoke(t, 1, "gate", "-dir", dir, "-tags", "alternate", "-report", rp)
	if !strings.Contains(out, "counterexample CONTROL") || !strings.Contains(out, "build ok=true") {
		t.Fatal(out)
	}
	r, raw := readReport(t, rp)
	if r.Verdict != "counterexample" || !r.Build.OK || len(r.Target.Tags) != 1 || r.Target.Tags[0] != "alternate" ||
		len(r.Snapshot.Files) != 1 || r.Snapshot.Files[0].Name != "alternate.go" || len(r.Results[0].Parameters) == 0 {
		t.Fatalf("report: %s", raw)
	}
	if cmd := strings.Join(r.Build.Command, " "); !strings.Contains(cmd, "-tags alternate") {
		t.Fatalf("build must use the proof's tags: %s", cmd)
	}
}

func TestUnknownAndAuditFailuresAreNotProof(t *testing.T) {
	dir := fixture(t, identity, passBody)
	rp := reportPath(t)
	invoke(t, 2, "gate", "-dir", dir, "-solve-timeout", "1ns", "-report", rp)
	if r, raw := readReport(t, rp); r.Verdict != "not-proved" || r.ExitCode != 2 || r.Results[0].Status != "unknown" || !r.Build.OK {
		t.Fatalf("unknown: %s", raw)
	}

	source(t, dir, "control.go", "package valve\n\n// goproof:obligation CONTROL\n// @ ensures out <= x\n"+passBody+"\n")
	invoke(t, 1, "gate", "-dir", dir, "-report", rp)
	r, raw := readReport(t, rp)
	if r.Verdict != "audit-failed" || r.ExitCode != 1 || r.Results[0].Status != "not-run" || len(r.Findings) != 1 || r.Findings[0].Kind != "spec-drift" || r.Build == nil || !r.Build.OK {
		t.Fatalf("audit: %s", raw)
	}
}

func TestReportReplacesStaleProof(t *testing.T) {
	rp := reportPath(t)
	source(t, filepath.Dir(rp), filepath.Base(rp), `{"verdict":"proved","exit_code":0}`)
	invoke(t, 2, "gate", "-dir", t.TempDir(), "-report", rp)
	if r, raw := readReport(t, rp); r.Verdict != "error" || r.ExitCode != 2 || r.Error == "" || r.Build != nil {
		t.Fatalf("stale report survived: %s", raw)
	}

	dir := fixture(t, identity, passBody)
	other := "amd64"
	if runtime.GOARCH == other {
		other = "arm64"
	}
	invoke(t, 2, "-dir", dir, "-goarch", other, "-report", rp)
	if r, raw := readReport(t, rp); r.Verdict != "unsupported" || !strings.Contains(r.Error, "runtime host target") {
		t.Fatalf("cross target: %s", raw)
	}
}

func TestHistoricalOptionsAreLabelled(t *testing.T) {
	dir := fixture(t, identity, passBody)
	invoke(t, 0, "-dir", dir, "-precision", "full", "-mode", "enforce", "-overflow", "-cache", "")
	for _, args := range [][]string{
		{"-cache", "/nonexistent"}, {"-precision", "changed"}, {"-precision", "audit"}, {"-mode", "report"},
		{"-overflow=false"}, {"-jobs", "4"}, {"-toolchain", "tc.json"}, {"-deadline", "1s"}, {"-heap-mb", "1"},
	} {
		if out := invoke(t, 2, append([]string{"gate", "-dir", dir}, args...)...); !strings.Contains(out, "unsupported by goproof-native") {
			t.Fatalf("%v: %s", args, out)
		}
	}
	for _, cmd := range []string{"setup", "doctor", "uninstall", "version"} {
		if out := invoke(t, 2, cmd); !strings.Contains(out, "unsupported") || !strings.Contains(out, "no fallback") {
			t.Fatalf("%s: %s", cmd, out)
		}
	}
	if out := invoke(t, 2, "lock", "-dir", dir, "-report", reportPath(t)); !strings.Contains(out, "unsupported") {
		t.Fatal(out)
	}
	if out := invoke(t, 0, "-h"); !strings.Contains(out, "UNSUPPORTED (historical JVM wrapper)") {
		t.Fatal(out)
	}
}

func TestSnapshotIsImmutable(t *testing.T) {
	dir := fixture(t, identity, passBody)
	target := gateinput.Target{GOOS: runtime.GOOS, GOARCH: runtime.GOARCH}
	src, err := gateinput.LoadSource(dir, target)
	if err != nil {
		t.Fatal(err)
	}
	snap := &Snapshot{Files: snapshotFiles(src)}
	if err := snap.verify(dir, target, src.Dir); err != nil {
		t.Fatal(err)
	}
	stage, overlay, err := stageOverlay(src)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := os.RemoveAll(stage); err != nil {
			t.Error(err)
		}
	})

	// The disk copy becomes uncompilable after the snapshot; the gate still
	// compiles exactly the proved bytes, and the post-run check refuses it.
	source(t, dir, "control.go", "package valve\n\nfunc Control( {\n")
	if b := goBuild(src, target, overlay); !b.OK {
		t.Fatalf("build did not use the snapshot overlay: %s", b.Output)
	}
	if err := snap.verify(dir, target, src.Dir); err == nil {
		t.Fatal("edited file not detected")
	}
	source(t, dir, "control.go", string(src.Files["control.go"]))
	source(t, dir, "extra.go", "package valve\n")
	if err := snap.verify(dir, target, src.Dir); err == nil || !strings.Contains(err.Error(), "selection changed") {
		t.Fatalf("added file not detected: %v", err)
	}
	if err := os.Remove(filepath.Join(dir, "extra.go")); err != nil {
		t.Fatal(err)
	}
	snap.Manifest = filepath.Join(dir, "goproof.spec.json")
	snap.ManifestSHA256, _ = fileDigest(snap.Manifest)
	if err := snap.verify(dir, target, src.Dir); err != nil {
		t.Fatal(err)
	}
	source(t, dir, "goproof.spec.json", `{}`)
	if err := snap.verify(dir, target, src.Dir); err == nil || !strings.Contains(err.Error(), "goproof.spec.json changed") {
		t.Fatalf("manifest edit not detected: %v", err)
	}
}

// TestGoOnlyNoJVM runs check and gate with PATH reduced to the Go command and
// trap executables for every historical backend, which record any execution.
func TestGoOnlyNoJVM(t *testing.T) {
	goTool, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	if goTool, err = filepath.EvalSymlinks(goTool); err != nil {
		t.Fatal(err)
	}
	bin, marker := t.TempDir(), filepath.Join(t.TempDir(), "jvm-executed")
	if err := os.Symlink(goTool, filepath.Join(bin, "go")); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"java", "javac", "gobra", "viper", "silicon", "z3", "sbt", "goproof"} {
		source(t, bin, name, "#!/bin/sh\necho \"$0 $*\" >> '"+marker+"'\nexit 97\n")
		if err := os.Chmod(filepath.Join(bin, name), 0o700); err != nil {
			t.Fatal(err)
		}
	}
	dir := fixture(t, identity, passBody)
	t.Setenv("PATH", bin)
	t.Setenv("JAVA_HOME", filepath.Join(bin, "no-jvm"))
	rp := reportPath(t)
	var out bytes.Buffer
	if code := run([]string{"gate", "-dir", dir, "-report", rp}, &out, &out); code != 0 {
		t.Fatalf("exit %d:\n%s", code, &out)
	}
	invoke(t, 1, "-dir", filepath.Join("..", "..", "examples", "timeout", "broken"))
	if data, err := os.ReadFile(marker); err == nil {
		t.Fatalf("historical backend executed:\n%s", data)
	}
	if r, raw := readReport(t, rp); r.Verdict != "proved" || !r.Build.OK || r.Backend.JVM {
		t.Fatalf("report: %s", raw)
	}
}
