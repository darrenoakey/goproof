package main

import (
	"encoding/json"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"
)

// A package is proved only if every function of it is. A refused function
// leaves it undecided, however many others are proved.
func TestPackageWithARefusedFunctionIsNotProved(t *testing.T) {
	const good = "package main\n\nensures r == 1\nfunc good() (r int) {\n\tr = 1\n}\n"
	const refused = "\nensures r == 2\nfunc wrong() (r int) {\n\tvar a, b = 5, 7\n\tr = a + b\n}\n"
	const refuted = "\nensures r == 2\nfunc refuted() (r int) {\n\tr = 1\n}\n"
	for _, c := range []struct {
		name, src, verdict string
		exit               int
	}{
		{"all proved", good, "proved", 0},
		{"one refused", good + refused, "undecided", 2},
		{"only a refused one", "package main\n" + refused, "undecided", 2},
		{"one refuted, one refused", good + refused + refuted, "refuted", 1},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "main.gobra")
			if err := os.WriteFile(path, []byte(c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			rep := &packageReport{Target: path}
			verifyPackage(rep, 20*time.Second)
			if rep.Verdict != c.verdict || rep.ExitCode != c.exit {
				t.Errorf("got %s, exit %d (%s); want %s, exit %d", rep.Verdict, rep.ExitCode, rep.Error, c.verdict, c.exit)
			}
		})
	}
}

// Two packages may have one package clause. A function of the imported one must
// not be proved in place of the verified one's.
func TestImportedPackageOfTheSameNameDoesNotStandIn(t *testing.T) {
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "sub"), 0o755); err != nil {
		t.Fatal(err)
	}
	const imported = "package main\n\nensures r == 1\nfunc f() (r int) {\n\tr = 1\n}\n"
	for name, src := range map[string]string{
		"main.gobra":    "package main\n\nimport s \"sub\"\n\nensures r == 1\nfunc f() (r int) {\n\tr = 2\n}\n\nfunc g() {\n\ts.f()\n}\n",
		"sub/sub.gobra": imported,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep := &packageReport{Target: filepath.Join(dir, "main.gobra")}
	rep.Options.Includes = []string{dir}
	verifyPackage(rep, 20*time.Second)
	if rep.ExitCode != 2 {
		t.Errorf("got %s, exit %d; want undecided, exit 2: %+v", rep.Verdict, rep.ExitCode, rep.Functions)
	}
}

// A reader of the report must not take a contract that was checked for a proof of the
// function: the body of Unused is wrong, and Gobra does not look at it either.
func TestAnImportedFunctionThatNothingCallsIsNotReportedAsProved(t *testing.T) {
	dir := t.TempDir()
	if err := os.Mkdir(filepath.Join(dir, "q"), 0o755); err != nil {
		t.Fatal(err)
	}
	for name, src := range map[string]string{
		"main.gobra": "package main\n\nimport \"q\"\n\npreserves true\nfunc f() {\n\ta := q.Used()\n\tassert a == 1\n}\n",
		"q/q.gobra":  "package q\n\nensures r == 1\nfunc Used() (r int) {\n\treturn 1\n}\n\nensures r == 1\nfunc Unused() (r int) {\n\treturn 2\n}\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep := &packageReport{Target: filepath.Join(dir, "main.gobra")}
	rep.Options.Includes = []string{dir}
	verifyPackage(rep, 20*time.Second)
	got := map[string]string{}
	for _, f := range rep.Functions {
		got[f.Package+"."+f.Function] = f.Status
		if f.Imported != (f.Package == "q") {
			t.Errorf("%s.%s: imported is %v", f.Package, f.Function, f.Imported)
		}
		if f.Needed != f.Imported { // of the package itself every function is
			t.Errorf("%s.%s: needed is %v", f.Package, f.Function, f.Needed)
		}
	}
	want := map[string]string{"main.f": "proved", "q.Used": "proved", "q.Unused": "contract-only"}
	if rep.Verdict != "proved" || !maps.Equal(got, want) {
		t.Errorf("got %s (%s) with %v; want proved with %v", rep.Verdict, rep.Error, got, want)
	}
}

// The report says what each entry checks. The names of the checks are those that the front
// end makes, so a lane that changes one of them has to change entryKind too.
func TestReportSaysTheKindOfEachEntry(t *testing.T) {
	const src = `package main

type I interface {
	ensures r >= 0
	m() (r int)
}

type T struct{ x int }

ensures r >= 0
func (t T) m() (r int) {
	return 1
}

pred p(x int) {
	x > 0
}

T implements I

func f() {
	x := 2
	requires x > 0
	ensures x > 3
	outline (
		x += 3
	)
}
`
	path := filepath.Join(t.TempDir(), "main.gobra")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	rep := &packageReport{Target: path}
	verifyPackage(rep, 20*time.Second)
	got := map[string][]int{}
	for _, f := range rep.Functions {
		if f.Package != "main" {
			t.Errorf("%s is in package %q", f.Function, f.Package)
		}
		if f.Kind != "function" && f.Kind != "predicate" {
			f.Line = 0 // the survey compares the lines of these two only
		}
		got[f.Kind] = append(got[f.Kind], f.Line)
	}
	for _, lines := range got {
		slices.Sort(lines)
	}
	want := map[string][]int{"function": {11, 21}, "predicate": {15}, "contract": {0}, "proof": {0}, "outline": {0}}
	if !maps.EqualFunc(got, want, slices.Equal[[]int]) {
		t.Errorf("got %v (%s, %s); want %v", got, rep.Verdict, rep.Error, want)
	}
}

func TestEntryKind(t *testing.T) {
	for name, want := range map[string]string{
		"p.f": "function", "p.T.m": "function", "p.(*T).m": "function", "p.gpointer[T].m": "function", "p.größe_2": "function",
		"(predicate p.q)": "predicate", "(contract of m at 4:2)": "contract", "(proof of p.(*T).m for m at 4:2)": "proof",
		"p.outline@3:2": "outline",
		"f":             "check", "p.f at 3:2": "check", "(something new)": "check", "p.loop#1": "check", "": "check",
	} {
		if got := entryKind(name); got != want {
			t.Errorf("%q is a %s, want %s", name, got, want)
		}
	}
	for _, c := range [][3]string{{"p.(*T).m", "p", "(*T).m"}, {"(proof of p.(*T).m for m at 4:2)", "main", "(proof of p.(*T).m for m at 4:2)"}, {"f", "main", "f"}} {
		if pkg, name := splitName(c[0], "main"); pkg != c[1] || name != c[2] {
			t.Errorf("%q is %q of %q", c[0], name, pkg)
		}
	}
}

// A reader must be able to tell a function of the package from one whose report says nothing.
func TestReportAlwaysSaysWhetherAFunctionIsImported(t *testing.T) {
	for _, imported := range []bool{false, true} {
		b, err := json.Marshal(packageFunction{Imported: imported, Needed: imported})
		var fields map[string]any
		if err == nil {
			err = json.Unmarshal(b, &fields)
		}
		for _, name := range []string{"imported", "needed"} {
			if got, ok := fields[name].(bool); err != nil || !ok || got != imported {
				t.Errorf("%s, %v, is written as %s (%v)", name, imported, b, err)
			}
		}
	}
}

func TestPackageVerdict(t *testing.T) {
	for _, c := range []struct {
		name                                  string
		errors, proved, own, missing, outside int
		noFunction                            bool
		want                                  string
		exit                                  int
	}{
		{"all proved", 0, 2, 2, 0, 0, false, "proved", 0},
		{"all proved, an import refused in part", 0, 2, 2, 0, 1, false, "proved", 0},
		{"one not proved", 0, 1, 2, 0, 0, false, "undecided", 2},
		{"one not proved, said to have none", 0, 1, 2, 0, 0, true, "undecided", 2},
		{"an error", 1, 1, 2, 0, 0, false, "refuted", 1},
		{"an error, said to have none", 1, 0, 0, 0, 0, true, "refuted", 1},
		{"nothing to prove", 0, 0, 0, 0, 0, false, "undecided", 2},
		{"nothing to prove, all checked", 0, 0, 0, 0, 0, true, "proved", 0},
		{"all proved, an imported check is not", 0, 2, 2, 1, 0, false, "undecided", 2},
		{"nothing to prove, an imported check is not", 0, 0, 0, 1, 0, true, "undecided", 2},
		{"an error, and an imported check is not proved", 1, 1, 2, 1, 0, false, "refuted", 1},
		{"nothing to prove, something refused", 0, 0, 0, 0, 1, true, "undecided", 2},
	} {
		if got, exit := packageVerdict(c.errors, c.proved, c.own, c.missing, c.outside, c.noFunction); got != c.want || exit != c.exit {
			t.Errorf("%s: got %s, exit %d; want %s, exit %d", c.name, got, exit, c.want, c.exit)
		}
	}
}
