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

// The package twin of each of the 75 generated programs decides as its
// single-file twin does, and both as the oracle of Gobra's rules says. The oracle's
// decisions count only with a receipt for these programs and this oracle:
// without one the test fails, and the twins are still compared.
func TestControlProgramsAgreeWithOracle(t *testing.T) {
	dir := filepath.Join("..", "..", "docs", "parity-packages", "control", "oracle")
	b, err := os.ReadFile(filepath.Join(dir, "programs.json"))
	if err != nil {
		t.Fatal(err)
	}
	var doc struct {
		Programs []json.RawMessage `json:"programs"`
	}
	if err := json.Unmarshal(b, &doc); err != nil {
		t.Fatal(err)
	}
	if len(doc.Programs) != 75 {
		t.Fatalf("%d programs, want 75", len(doc.Programs))
	}
	programs := make([]controlProgram, len(doc.Programs))
	inputs := make([]decisionInput, len(doc.Programs))
	for i, raw := range doc.Programs {
		if err := json.Unmarshal(raw, &programs[i]); err != nil {
			t.Fatal(err)
		}
		digest, err := canonicalDigest(raw)
		if err != nil {
			t.Fatal(err)
		}
		inputs[i] = decisionInput{Label: strconv.Itoa(i), SHA256: digest}
	}
	decider, err := os.ReadFile(filepath.Join(dir, "control_oracle.py"))
	if err != nil {
		t.Fatal(err)
	}
	decisions, undecided := consumeDecisions(filepath.Join(dir, "decisions.json"), inputs, []byte("{}"), decider)
	if undecided != nil {
		t.Errorf("the oracle's decisions are not used: %v", undecided)
	}
	refuted := 0
	for i, prog := range programs {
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
		if pkg != twin {
			t.Errorf("program %d (%v): package %s, twin %s", i, prog.Meta, pkg, twin)
		}
		if undecided != nil {
			continue
		}
		want := decisions[i].Status
		if pkg != want {
			t.Errorf("program %d (%v): package %s, oracle %s", i, prog.Meta, pkg, want)
		}
		if want == "refuted" {
			refuted++
		}
	}
	if undecided == nil && (refuted == 0 || refuted == 75) {
		t.Fatalf("oracle has %d refutations: it decides nothing", refuted)
	}
}

// Loops without an invariant: what they assign is forgotten, as in Gobra, and
// what follows a loop that no path leaves is never reached.
func TestLoopRegressionRows(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "control", "regressions", "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Cases []struct {
			ID      string   `json:"id"`
			File    string   `json:"file"`
			Verdict string   `json:"verdict"`
			Errors  []string `json:"errors"`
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
		if err != nil || proved != (c.Verdict == "verified") || !slices.Equal(got, c.Errors) {
			t.Errorf("%s: got %v, proved=%v, %v; want %s %v", c.ID, got, proved, err, c.Verdict, c.Errors)
		}
	}
}

// Two unmodified upstream files that Gobra accepts and Go rejects give exactly
// the documented type errors, no more: docs/parity-packages/divergences.
func TestDocumentedDivergences(t *testing.T) {
	dir := filepath.Join("..", "..", "docs", "parity-packages", "divergences")
	b, err := os.ReadFile(filepath.Join(dir, "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Cases []struct {
			File   string   `json:"file"`
			SHA256 string   `json:"sha256"`
			Native []string `json:"native"`
		} `json:"cases"`
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Cases) != 2 {
		t.Fatalf("%d cases, want 2", len(m.Cases))
	}
	for _, c := range m.Cases {
		path := filepath.Join(dir, c.File)
		src, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if got := sha256Hex(src); got != c.SHA256 {
			t.Errorf("%s was changed: sha256 %s", c.File, got)
			continue
		}
		got, proved, err := decideOneFile(t, path)
		if err != nil || proved || !slices.Equal(got, c.Native) {
			t.Errorf("%s: got %v, proved=%v, %v; want %v", c.File, got, proved, err, c.Native)
		}
	}
}

// Declaring a name again in its own block is a type error, as in Go. Legal Go
// outside the fragment is undecided and never a type error.
func TestPackageNamesFollowGoBlocks(t *testing.T) {
	for _, c := range []struct {
		name, src string
		want      string // proved, undecided, or the one error
	}{
		{"parameter again", "func f(x int) {\n\tx := 1\n}\n", "f.gobra:4 type_error"},
		{"result again", "func f() (r int) {\n\tr := 1\n}\n", "f.gobra:4 type_error"},
		{"local again", "func f() {\n\ta := 1\n\ta := 2\n}\n", "f.gobra:5 type_error"},
		{"var again", "func f() {\n\ta := 1\n\tvar a int = 2\n}\n", "f.gobra:5 type_error"},
		{"undefined in a nested block", "func f(x int) (r int) {\n\tif x > 0 {\n\t\tr = z\n\t}\n}\n", "f.gobra:5 type_error"},
		{"nested := hides a local", "func f(x int) {\n\ta := 1\n\tif x > 0 {\n\t\ta := 2\n\t}\n}\n", "undecided"},
		{"nested var hides a parameter", "func f(x int) {\n\tif x > 0 {\n\t\tvar x int = 2\n\t}\n}\n", "undecided"},
		{"loop variable hides a bool", "func f(x bool) {\n\tfor x := 0; x < 2; x++ {\n\t}\n}\n", "undecided"},
		{"name of an if statement", "func f(x int) (r int) {\n\tif y := x; y > 0 {\n\t\tr = y\n\t}\n}\n", "proved"},
		{"results forwarded", "func two() (a, b int) {\n\ta = 1\n\tb = 2\n}\n\nfunc add(a, b int) (r int) {\n\tr = a + b\n}\n\nfunc f() (r int) {\n\tr = add(two())\n}\n", "undecided"},
		// In the next two r is 1. A name of the loop that is kept after it would hide the later one.
		{"name of a loop body used again", "func f() (r int) {\n\tfor true {\n\t\tb := true\n\t\tbreak\n\t}\n\tb := 1\n\tr = b\n\tassert 0 >= r\n}\n", "f.gobra:10 assert_error:assertion_error"},
		{"loop variable used again", "func f() (r int) {\n\tfor b := true; b; {\n\t\tb = false\n\t}\n\tb := 1\n\tr = b\n\tassert 0 >= r\n}\n", "f.gobra:9 assert_error:assertion_error"},
		{"two variables in one declaration", "func f() (r int) {\n\tvar a, b = 5, 7\n\tr = a + b\n}\n", "proved"},
		{"two variables defined at once", "func f() (r int) {\n\ta, b := 5, 7\n\tr = a + b\n}\n", "proved"},
		{"local constant", "func f() (r int) {\n\tconst a = 5\n\tr = a\n}\n", "undecided"},
		{"variable of another type", "func f() (r int) {\n\tvar a int8\n\tif a == 0 {\n\t\tr = 1\n\t}\n}\n", "undecided"},
		{"call as a statement", "requires n > 0\nfunc g(n int) {\n}\n\nfunc f() {\n\tif true {\n\t\tg(1)\n\t}\n}\n", "proved"},
		{"call as a statement, wrong argument", "requires n > 0\nfunc g(n int) {\n}\n\nfunc f() {\n\tg(0)\n}\n", "f.gobra:8 precondition_error:assertion_error"},
		{"results returned in order", "ensures a == x && b == x + 1\nfunc f(x int) (a, b int) {\n\treturn x, x + 1\n}\n", "proved"},
		{"results swapped by a return", "func f(x int) (a, b int) {\n\ta = x\n\treturn b, a\n}\n", "undecided"},
		// Go and Gobra reject these. Calculating with unbounded numbers proved them.
		{"constant too large for int", "const c int = 99999999999999999999\n\nfunc f() {\n\tassert c > 0\n}\n", "undecided"},
		{"constant calculated too large", "func f() {\n\tx := 999999999 * 999999999 * 999999999\n\tassert x > 0\n}\n", "undecided"},
		{"clause with a constant too large", "func f() {\n\tassert 999999999 * 999999999 * 999999999 > 0\n}\n", "undecided"},
		{"named constants multiplied", "const c = 999999999\n\nfunc f() {\n\tassert c * c * c > 0\n}\n", "undecided"},
		{"largest int", "const c int = 9223372036854775807\n\nfunc f() {\n\tassert c > 0\n}\n", "proved"},
		{"one name in two blocks", "func f(x int) (r int) {\n\tif x > 0 {\n\t\ty := 1\n\t\tr = y\n\t} else {\n\t\ty := 1\n\t\tr = y\n\t}\n\tassert r == 1\n}\n", "proved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "f.gobra")
			if err := os.WriteFile(path, []byte("package main\n\n"+c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			sites, proved, err := decideOneFile(t, path)
			got := strings.Join(sites, ", ")
			switch {
			case err != nil:
				got = "undecided"
			case proved:
				got = "proved"
			}
			if got != c.want {
				t.Errorf("got %s (%v), want %s", got, err, c.want)
			}
		})
	}
}
