package nativegobra_test

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

type controlManifest struct {
	Cases []struct {
		ID          string `json:"id"`
		File        string `json:"file"`
		Verdict     string `json:"verdict"`
		Diagnostics []struct {
			Line int    `json:"line"`
			Kind string `json:"kind"`
		} `json:"diagnostics"`
	} `json:"cases"`
	CrossLane []struct {
		LoopsID     string `json:"loops_id"`
		Path        string `json:"path"`
		Verdict     string `json:"verdict"`
		Diagnostics []struct {
			Line int    `json:"line"`
			Kind string `json:"kind"`
		} `json:"diagnostics"`
	} `json:"cross_lane"`
}

// decideOneFile runs one file as a one-file package, as upstream's regressions
// harness verifies it, and returns the sites of its type errors or of its
// refutations, with Gobra's id, and whether every function was proved.
func decideOneFile(t *testing.T, path string) (sites []string, proved bool, err error) {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, false, err
	}
	name := filepath.Base(path)
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: name, Src: b}}, front.PackageOptions{Include: []string{filepath.Dir(path)}})
	var typed *front.RawTypeErrors
	if errors.As(err, &typed) {
		for _, d := range typed.Diagnostics() {
			sites = append(sites, filepath.Base(d.Position.Filename)+":"+strconv.Itoa(d.Position.Line)+" type_error")
		}
		slices.Sort(sites)
		return sites, false, nil
	}
	if err != nil {
		return nil, false, err
	}
	if len(p.Outside) != 0 {
		return nil, false, errors.New("outside the fragment: " + p.Outside[0].Reason)
	}
	prover := nativegobra.NewProver(p.Functions)
	proved = true
	for _, f := range p.Functions {
		out := prover.Prove(context.Background(), f.Name)
		switch out.Status {
		case "proved":
		case "counterexample", "abstract-counterexample":
			proved = false
			sites = append(sites, filepath.Base(out.Position.Filename)+":"+strconv.Itoa(out.Position.Line)+" "+nativegobra.GobraError(out))
		default:
			return nil, false, errors.New(f.Name + ": " + out.Status + ": " + out.Reason)
		}
	}
	slices.Sort(sites)
	return sites, proved, nil
}

func controlSites(ds []struct {
	Line int    `json:"line"`
	Kind string `json:"kind"`
}) []string {
	var out []string
	for _, d := range ds {
		out = append(out, strconv.Itoa(d.Line)+" "+d.Kind)
	}
	slices.Sort(out)
	return out
}

// The two control-flow files no suite protected, and the nineteen rows of the
// loops matrix replayed as one-file packages, decide exactly as annotated:
// every function proved, or every annotated site with Gobra's id.
func TestControlFlowRowsDecideAsAnnotated(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "control", "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m controlManifest
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Cases) != 2 || len(m.CrossLane) != 19 {
		t.Fatalf("%d rows, %d cross-lane; want 2, 19", len(m.Cases), len(m.CrossLane))
	}
	check := func(id, path string, verdict string, want []string) {
		t.Helper()
		got, proved, err := decideOneFile(t, path)
		if err != nil {
			t.Errorf("%s: %v", id, err)
			return
		}
		switch verdict {
		case "verified":
			if !proved || len(got) != 0 {
				t.Errorf("%s: verified upstream, got proved=%v %v", id, proved, got)
			}
		default:
			var wantSites []string
			for _, w := range want {
				wantSites = append(wantSites, w)
			}
			slices.Sort(wantSites)
			// sites carry the file name; the manifest carries only the line
			var gotNoFile []string
			for _, g := range got {
				if i := strings.IndexByte(g, ':'); i >= 0 {
					gotNoFile = append(gotNoFile, g[i+1:])
				}
			}
			slices.Sort(gotNoFile)
			// an upstream annotation may name only the first part of Gobra's id
			same := len(gotNoFile) == len(wantSites) && slices.EqualFunc(gotNoFile, wantSites, func(g, w string) bool {
				return strings.HasPrefix(g, w) && (len(g) == len(w) || g[len(w)] == ':')
			})
			if proved || !same {
				t.Errorf("%s: want %v, got proved=%v %v", id, wantSites, proved, gotNoFile)
			}
		}
	}
	for _, c := range m.Cases {
		check(c.ID, filepath.Join("..", "..", "docs", "parity-packages", "control", c.File), c.Verdict, controlSites(c.Diagnostics))
	}
	for _, c := range m.CrossLane {
		check(c.LoopsID, filepath.Join("..", "..", "docs", "parity-loops", c.Path), c.Verdict, controlSites(c.Diagnostics))
	}
}

type controlProgram struct {
	Files map[string]string `json:"files"`
	Twin  string            `json:"twin"`
	Meta  map[string]any    `json:"meta"`
}

func decideTexts(t *testing.T, sources []front.PackageSource, include string) (f string, err error) {
	t.Helper()
	p, err := front.LoadGobraPackage(sources, front.PackageOptions{Include: []string{include}})
	if err != nil {
		return "", err
	}
	if len(p.Outside) != 0 {
		return "", errors.New("outside the fragment: " + p.Outside[0].Reason)
	}
	for _, fn := range p.Functions {
		if fn.Name != "main.f" && fn.Name != "f" {
			continue
		}
		out := nativegobra.NewProver(p.Functions).Prove(context.Background(), fn.Name)
		switch out.Status {
		case "proved":
			return "proved", nil
		case "counterexample", "abstract-counterexample":
			return "refuted", nil
		default:
			return "", errors.New("f: " + out.Status + ": " + out.Reason)
		}
	}
	return "", errors.New("no function f")
}

// The 75 generated programs decide as the exact oracle says, and the package
// twin decides as its single-file twin does.
func TestControlProgramsAgreeWithOracle(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "control", "oracle", "programs.json"))
	if err != nil {
		t.Fatal(err)
	}
	var doc struct {
		Programs []controlProgram `json:"programs"`
	}
	if err := json.Unmarshal(b, &doc); err != nil {
		t.Fatal(err)
	}
	db, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "control", "oracle", "decisions.json"))
	if err != nil {
		t.Fatal(err)
	}
	var decisions map[string]struct {
		F struct {
			Status  string `json:"status"`
			Witness *int   `json:"witness"`
		} `json:"f"`
	}
	if err := json.Unmarshal(db, &decisions); err != nil {
		t.Fatal(err)
	}
	if len(doc.Programs) != 75 || len(decisions) != 75 {
		t.Fatalf("%d programs, %d decisions; want 75, 75", len(doc.Programs), len(decisions))
	}
	refuted := 0
	for i, prog := range doc.Programs {
		dir := t.TempDir()
		var sources []front.PackageSource
		for name, text := range prog.Files {
			// lib.gobra is the imported package: it lives in lib/, for import "lib"
			if name == "lib.gobra" {
				name = filepath.Join("lib", name)
			}
			sub := filepath.Dir(name)
			if sub != "." {
				if err := os.MkdirAll(filepath.Join(dir, sub), 0o755); err != nil {
					t.Fatal(err)
				}
			}
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
			if sub == "." && name == "main.gobra" {
				sources = append(sources, front.PackageSource{Name: name, Src: []byte(text)})
			}
		}
		pkg, err := decideTexts(t, sources, dir)
		if err != nil {
			t.Errorf("program %d: %v", i, err)
			continue
		}
		twin, err := decideTexts(t, []front.PackageSource{{Name: "twin.gobra", Src: []byte(prog.Twin)}}, dir)
		if err != nil {
			t.Errorf("program %d twin: %v", i, err)
			continue
		}
		want := decisions[strconv.Itoa(i)].F.Status
		if pkg != want || twin != want {
			t.Errorf("program %d (%v): package %s, twin %s, oracle %s", i, prog.Meta, pkg, twin, want)
		}
		if want == "refuted" {
			refuted++
		}
	}
	if refuted == 0 || refuted == 75 {
		t.Fatalf("oracle has %d refutations: it decides nothing", refuted)
	}
}

// Regression rows written for this slice: a loop that runs no iteration was
// refuted by sealed verifiers up to 3be3e69, and a loop no path leaves was run
// forever. Each row states its verdict; an undecided row must not be proved or
// refuted. The rows without package features must also be decided the same way
// by the raw command, which shares the loop executor.
func TestLoopRegressionRows(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "control", "regressions", "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Cases []struct {
			ID      string `json:"id"`
			File    string `json:"file"`
			Verdict string `json:"verdict"`
		} `json:"cases"`
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Cases) != 5 {
		t.Fatalf("%d rows, want 5", len(m.Cases))
	}
	for _, c := range m.Cases {
		path := filepath.Join("..", "..", "docs", "parity-packages", "control", c.File)
		got, proved, err := decideOneFile(t, path)
		if err != nil {
			if c.Verdict != "undecided" {
				t.Errorf("%s: %v", c.ID, err)
			}
			continue
		}
		switch c.Verdict {
		case "verified":
			if !proved {
				t.Errorf("%s: want proved, got %v", c.ID, got)
			}
		case "undecided":
			t.Errorf("%s: want undecided, got proved=%v %v", c.ID, proved, got)
		}
	}
}
