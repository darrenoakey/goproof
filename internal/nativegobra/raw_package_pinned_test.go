package nativegobra_test

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"testing"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// pinnedPackageRow is one row of docs/parity-packages/manifest.json.
type pinnedPackageRow struct {
	ID        string            `json:"id"`
	Dir       string            `json:"dir"`
	Roots     []string          `json:"roots"`
	Files     map[string]string `json:"files"`
	Reference *struct {
		Verdict     string `json:"verdict"`
		Diagnostics []struct {
			File string `json:"file"`
			Line int    `json:"line"`
			Kind string `json:"kind"`
		} `json:"diagnostics"`
	} `json:"reference"`
}

func pinnedPackageRows(t testing.TB) []pinnedPackageRow {
	t.Helper()
	b, err := os.ReadFile(filepath.Join("..", "..", "docs", "parity-packages", "manifest.json"))
	if err != nil {
		t.Fatal(err)
	}
	var m struct{ Cases []pinnedPackageRow }
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	return m.Cases
}

// loadPinnedPackage loads one row exactly as upstream verifies it: the package
// is the root files of the row (each mainN.gobra of a regressions directory is
// its own case), and the include directory is the directory of the row.
func loadPinnedPackage(row pinnedPackageRow) (*front.Program, error) {
	base := filepath.Join("..", "..", "docs", "parity-packages", row.Dir)
	var sources []front.PackageSource
	for _, r := range row.Roots {
		b, err := os.ReadFile(filepath.Join(base, r))
		if err != nil {
			return nil, err
		}
		sources = append(sources, front.PackageSource{Name: r, Src: b})
	}
	return front.LoadGobraPackage(sources, front.PackageOptions{Include: []string{base}})
}

// decidePackage is what the package command decides for a loaded program:
// every function of the verified package, as Gobra reports it.
func decidePackage(p *front.Program, t *testing.T) (status, kind, site map[string]string) {
	status, kind, site = map[string]string{}, map[string]string{}, map[string]string{}
	prover := nativegobra.NewProver(p.Functions)
	for _, f := range p.Functions {
		if !inRoot(p, f) {
			continue
		}
		out := prover.Prove(context.Background(), f.Name)
		status[f.Name] = oracleStatus(out.Status)
		if out.Status == "counterexample" || out.Status == "abstract-counterexample" {
			kind[f.Name] = nativegobra.GobraError(out)
			site[f.Name] = filepath.Base(out.Position.Filename) + ":" + strconv.Itoa(out.Position.Line) + " "
		}
	}
	return status, kind, site
}

func inRoot(p *front.Program, f front.Function) bool {
	name := filepath.Base(f.Position.Filename)
	for _, i := range p.Imports {
		if slices.Contains(i.Files, name) {
			return false
		}
	}
	return slices.Contains(p.Files, name)
}

// Every pinned upstream row decides exactly as its annotations say: the
// type-error sites (file, line and kind), or every function proved, or the
// refutation at its site with Gobra's error id.
func TestPinnedPackageRowsDecideAsAnnotated(t *testing.T) {
	rows := pinnedPackageRows(t)
	if len(rows) != 21 {
		t.Fatalf("%d pinned rows, want 21", len(rows))
	}
	for _, row := range rows {
		p, err := loadPinnedPackage(row)
		var got []string
		var typed *front.RawTypeErrors
		switch {
		case errors.As(err, &typed):
			for _, d := range typed.Diagnostics() {
				got = append(got, filepath.Base(d.Position.Filename)+":"+strconv.Itoa(d.Position.Line)+" type_error")
			}
		case err != nil:
			t.Errorf("%s: %v", row.ID, err)
			continue
		default:
			status, kind, sites := decidePackage(p, t)
			for name, s := range status {
				switch s {
				case "proved":
				case "refuted":
					got = append(got, sites[name]+kind[name])
				default:
					got = append(got, name+":"+s)
				}
			}
		}
		slices.Sort(got)
		var want []string
		for _, d := range row.Reference.Diagnostics {
			want = append(want, d.File+":"+strconv.Itoa(d.Line)+" "+d.Kind)
		}
		slices.Sort(want)
		if row.Reference.Verdict == "verified" {
			want = nil
		}
		if !slices.Equal(got, want) {
			t.Errorf("%s [%s]: got %v, want %v", row.ID, row.Reference.Verdict, got, want)
		}
	}
}

// A call of a name that no package defines is a type error at the call, as
// Gobra reports it. Only a predeclared name, a conversion or a builtin, makes
// a function outside the fragment instead.
func TestPackageUndefinedCalleeIsATypeError(t *testing.T) {
	_, err := front.LoadGobraPackage([]front.PackageSource{{Name: "a.gobra", Src: []byte("package pkg\n\nfunc foo() {\n\tvar x int\n\tx = bar()\n\tassert x == 1\n}\n")}}, front.PackageOptions{})
	var typed *front.RawTypeErrors
	if !errors.As(err, &typed) {
		t.Fatalf("want type errors, got %v", err)
	}
	var got []string
	for _, d := range typed.Diagnostics() {
		got = append(got, filepath.Base(d.Position.Filename)+":"+strconv.Itoa(d.Position.Line)+" "+d.Message)
	}
	if want := []string{"a.gobra:5 undefined: bar"}; !slices.Equal(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
}

// A conversion is outside the fragment: the function is undecided, never
// refuted and never proved.
func TestPackageConversionIsOutsideTheFragment(t *testing.T) {
	p, err := front.LoadGobraPackage([]front.PackageSource{{Name: "a.gobra", Src: []byte("package pkg\n\nfunc foo() {\n\tvar x int\n\tx = int8(7)\n\tassert x == 7\n}\n\nfunc ok() {\n\tassert 1 == 1\n}\n")}}, front.PackageOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Outside) != 1 || p.Outside[0].Name != "pkg.foo" || len(p.Functions) != 1 || p.Functions[0].Name != "pkg.ok" {
		t.Fatalf("outside %+v, functions %+v", p.Outside, p.Functions)
	}
	if out := nativegobra.NewProver(p.Functions).Prove(context.Background(), "pkg.ok"); out.Status != "proved" {
		t.Fatalf("ok: %s %s", out.Status, out.Reason)
	}
}
