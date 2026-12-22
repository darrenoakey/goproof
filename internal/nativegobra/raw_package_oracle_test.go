package nativegobra_test

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

type oracleProgram struct {
	Files      map[string]string `json:"files"`
	Roots      []string          `json:"roots"`
	Exit       int               `json:"exit"`
	TypeErrors [][]any           `json:"type_errors"`
	Functions  map[string]struct {
		Status string `json:"status"`
		File   string `json:"file"`
		Line   int    `json:"line"`
		Kind   string `json:"kind"`
	} `json:"functions"`
}

// oracleStatus is the word the oracle uses for a verdict of the verifier.
func oracleStatus(status string) string {
	switch status {
	case "counterexample", "abstract-counterexample":
		return "refuted"
	case "unknown":
		return "undecided"
	}
	return status
}

// The independent oracle of docs/parity-packages decides each generated
// multi-file program; the verifier must decide the same.
func TestGeneratedPackageProgramsAgreeWithOracle(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "oracle", "packages.json"))
	if err != nil {
		t.Fatal(err)
	}
	var doc struct {
		Programs []oracleProgram `json:"programs"`
	}
	if err := json.Unmarshal(b, &doc); err != nil {
		t.Fatal(err)
	}
	if len(doc.Programs) != 215 {
		t.Fatalf("oracle has %d programs, want 215", len(doc.Programs))
	}
	for i, prog := range doc.Programs {
		prog := prog
		t.Run(strconv.Itoa(i), func(t *testing.T) {
			dir := t.TempDir()
			for name, text := range prog.Files {
				p := filepath.Join(dir, filepath.FromSlash(name))
				if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(p, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			var sources []front.PackageSource
			roots := append([]string(nil), prog.Roots...)
			slices.Sort(roots)
			for _, r := range roots {
				src, err := os.ReadFile(filepath.Join(dir, r))
				if err != nil {
					t.Fatal(err)
				}
				sources = append(sources, front.PackageSource{Name: r, Src: src})
			}
			p, err := front.LoadGobraPackage(sources, front.PackageOptions{Include: []string{dir}})
			var typed *front.RawTypeErrors
			var gotErrors []string
			var status map[string]string
			var kinds map[string]string
			var functions map[string]string
			switch {
			case errors.As(err, &typed):
				for _, d := range typed.Diagnostics() {
					gotErrors = append(gotErrors, filepath.Base(d.Position.Filename)+":"+strconv.Itoa(d.Position.Line))
				}
			case err != nil:
				t.Fatalf("load: %v", err)
			default:
				status, kinds = map[string]string{}, map[string]string{} // kinds: Gobra's id of each refutation
				functions = map[string]string{}
				for _, f := range p.Functions {
					functions[f.Name] = filepath.Base(f.Position.Filename)
				}
				prover := nativegobra.NewProver(p.Functions)
				for _, f := range p.Functions {
					out := prover.Prove(context.Background(), f.Name)
					status[f.Name] = oracleStatus(out.Status)
					if out.Status == "counterexample" || out.Status == "abstract-counterexample" {
						kinds[f.Name] = nativegobra.GobraError(out)
					}
				}
			}
			var wantErrors []string
			for _, e := range prog.TypeErrors {
				wantErrors = append(wantErrors, e[0].(string)+":"+strconv.Itoa(int(e[1].(float64))))
			}
			sort.Strings(gotErrors)
			sort.Strings(wantErrors)
			if !slices.Equal(gotErrors, wantErrors) {
				t.Fatalf("type errors %v, want %v", gotErrors, wantErrors)
			}
			for name, want := range prog.Functions {
				got, ok := status["main."+name]
				if len(p.Imports) > 0 && !ok {
					// the oracle names a function by its name alone; ours is PACKAGE.NAME
					for k := range status {
						if len(k) > len(name)+1 && k[len(k)-len(name)-1:] == "."+name {
							got, ok = status[k], true
							break
						}
					}
				}
				if !ok || got != want.Status {
					t.Fatalf("function %s: %s, want %s (all: %v)", name, got, want.Status, status)
				}
				if want.Status == "refuted" {
					if kind, ok := func() (string, bool) {
						for k, v := range kinds {
							if strings.HasSuffix(k, "."+name) || k == name {
								return v, true
							}
						}
						return "", false
					}(); !ok || kind != want.Kind {
						t.Fatalf("function %s: Gobra error id %q, want exactly %q", name, kind, want.Kind)
					}
				}
			}
			// exit, as the oracle computes it: 1 for a type error or a refutation,
			// 0 when every function is proved, else 2
			gotExit := 2
			if len(gotErrors) != 0 {
				gotExit = 1
			} else {
				refuted, proved := 0, 0
				// only the verified package counts, as in Gobra: an imported
				// package is not verified again
				roots := map[string]bool{}
				for _, r := range prog.Roots {
					roots[r] = true
				}
				own := map[string]string{}
				for k, s := range status {
					if f := functions[k]; roots[f] {
						own[k] = s
					}
				}
				status = own
				for _, s := range status {
					switch s {
					case "proved":
						proved++
					case "refuted":
						refuted++
					}
				}
				switch {
				case refuted != 0:
					gotExit = 1
				case proved == len(status) && len(status) != 0:
					gotExit = 0
				}
			}
			if gotExit != prog.Exit {
				t.Fatalf("exit %d, want %d (status %v, errors %v)", gotExit, prog.Exit, status, gotErrors)
			}
		})
	}
}
