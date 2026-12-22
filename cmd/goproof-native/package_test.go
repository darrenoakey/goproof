package main

import (
	"os"
	"path/filepath"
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
