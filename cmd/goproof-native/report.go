package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/gateinput"
)

// reportSchema versions the JSON below. Field names follow the historical
// `goproof check -report` document where the meaning is the same; fields with
// no native counterpart (cache key, toolchain description) are absent rather
// than faked.
const reportSchema = "goproof-native-report-v1"

// Boundaries are reported verbatim with every native result: a "proved"
// verdict means exactly this much and no more.
var Boundaries = []string{
	"Backend is the experimental pure-Go preview (go/types frontend, bit-vector encoding and exact linear integer reasoning over Gini SAT); it is trusted, not machine-checked, and is not Gobra parity.",
	"No JVM, Gobra, Viper, Z3 or historical GoProof v0.1.0 backend is run or used as a fallback; a native non-proof stays a non-proof.",
	"The locked manifest selects obligations; selected functions and their local call dependencies must be proved. Assumptions and package-level specifications are refused, not trusted.",
	"Only the build-selected files for the stated GOOS/GOARCH/tags are covered, as the exact byte snapshot whose SHA-256 digests are reported; other configurations are separate targets.",
	"Only the runtime host target of the verifier binary, built with the same Go version, is supported.",
	"Heap support is limited to Boolean or signed integer cells, guarded if paths, Boolean conditional postconditions, literal permissions, and same-file direct/deferred transfers to leaf procedures. General heap, predicates, quantifiers, concurrency and cgo are refused, never assumed.",
	"Calls are direct, local and acyclic, with loop-free caller and callee, named scalar inputs and a single named result. Abstract call models are not concrete counterexamples.",
	"Scalar loop invariants are checked by induction; abstract loop-head models are not concrete counterexamples.",
	"unknown, unsupported, error, audit-failed and source-changed mean the proof was not established; none of them is by itself evidence of a bug, and none counts as proof.",
}

// Backend names exactly what produced the verdicts. There is no fallback.
type Backend struct {
	Name      string `json:"name"`
	Engine    string `json:"engine"`
	GoVersion string `json:"go_version"`
	JVM       bool   `json:"jvm"`
	Fallback  string `json:"fallback"`
}

func nativeBackend() Backend {
	return Backend{
		Name:      "goproof-native-experimental",
		Engine:    "pure Go: go/types frontend, finite bit-vectors and exact linear integer reasoning over Gini SAT (github.com/darrenoakey/goproof/solver)",
		GoVersion: runtime.Version(),
		JVM:       false,
		Fallback:  "none",
	}
}

type Report struct {
	Schema      string                 `json:"schema"`
	Tool        string                 `json:"tool"`
	Command     string                 `json:"command"`
	Backend     Backend                `json:"backend"`
	Dir         string                 `json:"dir"`
	Package     string                 `json:"package"`
	Target      gateinput.Target       `json:"target"`
	Precision   string                 `json:"precision"`
	Mode        string                 `json:"mode"`
	Snapshot    *Snapshot              `json:"source_snapshot,omitempty"`
	Findings    []gateinput.Finding    `json:"findings"`
	Results     []*Result              `json:"results"`
	Assumptions []gateinput.Assumption `json:"assumptions"`
	Boundaries  []string               `json:"soundness_boundaries"`
	Timing      Timing                 `json:"timing"`
	Build       *BuildResult           `json:"build,omitempty"`
	Error       string                 `json:"error,omitempty"`
	Verdict     string                 `json:"verdict"`
	ExitCode    int                    `json:"exit_code"`
}

// Result is one obligation. Status is proved | counterexample | unknown |
// not-run; only proved is a proof.
type Result struct {
	ID                string      `json:"id"`
	Func              string      `json:"func"`
	Status            string      `json:"status"`
	Reason            string      `json:"reason,omitempty"`
	Position          string      `json:"position,omitempty"`
	Parameters        []Parameter `json:"parameters,omitempty"`
	AbstractModel     []Parameter `json:"abstract_model,omitempty"`
	AbstractModelKind string      `json:"abstract_model_kind,omitempty"`
	Callee            string      `json:"callee,omitempty"`
	BlockedBy         string      `json:"blocked_by,omitempty"`
	Seconds           float64     `json:"seconds"`
}

type Parameter struct {
	Name  string `json:"name"`
	Value string `json:"value"`
}

type Timing struct {
	AuditSeconds float64 `json:"audit_seconds"`
	ProveSeconds float64 `json:"prove_seconds"`
	TotalSeconds float64 `json:"total_seconds"`
}

// BuildResult is the `go build` half of the gate. It compiles the proved
// snapshot bytes through -overlay, so a file edited mid-run cannot make the
// build and the proof cover different text.
type BuildResult struct {
	OK              bool     `json:"ok"`
	Seconds         float64  `json:"seconds"`
	Command         []string `json:"command"`
	SnapshotOverlay bool     `json:"snapshot_overlay"`
	Output          string   `json:"output,omitempty"`
}

// Snapshot pins the exact inputs of one run. The proof consumes Files from
// memory; after proving (and building), the run re-selects and re-reads them
// and refuses the verdict if anything differs.
type Snapshot struct {
	Files              []SnapshotFile `json:"files"`
	ForeignFiles       bool           `json:"foreign_files"`
	GoVersion          string         `json:"module_go_version,omitempty"`
	CgoEnabled         string         `json:"target_cgo_enabled,omitempty"`
	Manifest           string         `json:"manifest"`
	ManifestSHA256     string         `json:"manifest_sha256"`
	Requirements       string         `json:"requirements,omitempty"`
	RequirementsSHA256 string         `json:"requirements_sha256,omitempty"`
	UnchangedAfterRun  bool           `json:"unchanged_after_run"`
}

type SnapshotFile struct {
	Name   string `json:"name"`
	SHA256 string `json:"sha256"`
}

func digest(data []byte) string {
	h := sha256.Sum256(data)
	return hex.EncodeToString(h[:])
}

func fileDigest(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	return digest(data), nil
}

func snapshotFiles(src *gateinput.Source) []SnapshotFile {
	files := make([]SnapshotFile, 0, len(src.Order))
	for _, name := range src.Order {
		files = append(files, SnapshotFile{Name: name, SHA256: digest(src.Files[name])})
	}
	return files
}

// verify re-runs build selection and re-reads every pinned input. Any
// difference means the reported verdict would not describe the files on disk.
func (s *Snapshot) verify(dir string, target gateinput.Target, srcDir string) error {
	again, err := gateinput.LoadSource(dir, target)
	if err != nil {
		return fmt.Errorf("re-select source: %w", err)
	}
	if again.Dir != srcDir {
		return fmt.Errorf("package directory moved from %s to %s", srcDir, again.Dir)
	}
	if (s.GoVersion != "" || s.CgoEnabled != "") && (again.GoVersion != s.GoVersion || again.CgoEnabled != s.CgoEnabled) {
		return fmt.Errorf("module Go language or cgo selection changed during the run")
	}
	if again.ForeignFiles != s.ForeignFiles {
		return fmt.Errorf("foreign source selection changed")
	}
	now := snapshotFiles(again)
	if len(now) != len(s.Files) {
		return fmt.Errorf("build selection changed from %d to %d file(s)", len(s.Files), len(now))
	}
	for i := range now {
		if now[i] != s.Files[i] {
			return fmt.Errorf("build-selected file %s changed during the run", s.Files[i].Name)
		}
	}
	for _, pinned := range []struct{ path, sha string }{{s.Manifest, s.ManifestSHA256}, {s.Requirements, s.RequirementsSHA256}} {
		if pinned.path == "" || pinned.sha == "" {
			continue
		}
		sha, err := fileDigest(pinned.path)
		if err != nil {
			return err
		}
		if sha != pinned.sha {
			return fmt.Errorf("%s changed during the run", pinned.path)
		}
	}
	return nil
}

// stageOverlay writes the snapshot to a private directory and returns a
// `go build -overlay` file that replaces every selected file with its
// snapshot bytes.
func stageOverlay(src *gateinput.Source) (dir, overlay string, err error) {
	if dir, err = os.MkdirTemp("", "goproof-native-overlay-"); err != nil {
		return "", "", err
	}
	replace := make(map[string]string, len(src.Order))
	for _, name := range src.Order {
		staged := filepath.Join(dir, name) // a build-selected basename
		if err = os.WriteFile(staged, src.Files[name], 0o600); err != nil {
			_ = os.RemoveAll(dir)
			return "", "", err
		}
		replace[filepath.Join(src.Dir, name)] = staged
	}
	data, err := json.Marshal(map[string]any{"Replace": replace})
	if err == nil {
		overlay = filepath.Join(dir, "overlay.json")
		err = os.WriteFile(overlay, data, 0o600)
	}
	if err != nil {
		_ = os.RemoveAll(dir)
		return "", "", err
	}
	return dir, overlay, nil
}

// goBuild runs the compiler on the same target, tags and GOFLAGS-free
// environment that selected the proof's files.
func goBuild(src *gateinput.Source, target gateinput.Target, overlay string) *BuildResult {
	start := time.Now()
	args := []string{"build", "-tags", target.TagArg(), "-overlay", overlay, "-o", os.DevNull, "."}
	cmd := exec.Command("go", args...)
	cmd.Dir, cmd.Env = src.Dir, target.Env()
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	err := cmd.Run()
	text := strings.TrimSpace(out.String())
	if err != nil && text == "" {
		text = err.Error()
	}
	return &BuildResult{OK: err == nil, Seconds: time.Since(start).Seconds(), Command: append([]string{"go"}, args...), SnapshotOverlay: true, Output: text}
}

// reportDestination rejects accidental writes over the proof inputs.
func reportDestination(dest string, inputs []string) error {
	real := func(name string) (string, error) {
		p, err := filepath.Abs(name)
		if err != nil {
			return "", err
		}
		dir, err := filepath.EvalSymlinks(filepath.Dir(p))
		if err != nil {
			return "", err
		}
		return filepath.Join(dir, filepath.Base(p)), nil
	}
	d, err := real(dest)
	if err != nil {
		return err
	}
	info, _ := os.Stat(d)
	for _, file := range inputs {
		name, err := real(file)
		if err != nil {
			continue
		}
		src, _ := os.Stat(name)
		if name == d || (src != nil && info != nil && os.SameFile(info, src)) {
			return fmt.Errorf("report destination overlaps proof input %s", file)
		}
	}
	return nil
}

// writeReport atomically replaces the destination after a successful write.
func writeReport(path string, r *Report) (err error) {
	data, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		return err
	}
	tmp, err := os.CreateTemp(filepath.Dir(path), ".goproof-native-report-*")
	if err != nil {
		return err
	}
	defer func() {
		if err != nil {
			err = errors.Join(err, os.Remove(tmp.Name()))
		}
	}()
	if _, err = tmp.Write(append(data, '\n')); err != nil {
		return errors.Join(err, tmp.Close())
	}
	if err = tmp.Chmod(0o644); err != nil {
		return errors.Join(err, tmp.Close())
	}
	if err = tmp.Close(); err != nil {
		return err
	}
	return os.Rename(tmp.Name(), path)
}
