package front

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"go/ast"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// These tests need the typing rules of the types lane: without them every file
// with a literal is refused.

var errRefused = errors.New("refused")

func frontendDoc(t *testing.T, path ...string) []byte {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(append([]string{"..", "..", "..", "docs", "parity-lanes", "frontend"}, path...)...))
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// sharedLines loads one file and gives the lines of its type errors.
func sharedLines(name string, src []byte) (lines []int, p *Program, err error) {
	p, err = loadSharedPackage([]PackageSource{{Name: filepath.Base(name), Src: src}}, PackageOptions{}, errRefused)
	var typed *RawTypeErrors
	if errors.As(err, &typed) {
		for _, d := range typed.Diagnostics() {
			lines = append(lines, d.Position.Line)
		}
	}
	return lines, p, err
}

// TestPinnedTypeErrors compares with upstream's annotations. A file of the group
// "open" may be refused, but what is reported about it must be right.
func TestPinnedTypeErrors(t *testing.T) {
	var m struct {
		Rows []struct {
			File, SHA256, Group string
			Lines               []int `json:"type_error_lines"`
		}
	}
	if err := json.Unmarshal(frontendDoc(t, "manifest.json"), &m); err != nil {
		t.Fatal(err)
	}
	if len(m.Rows) == 0 {
		t.Fatal("no pinned file")
	}
	for _, row := range m.Rows {
		t.Run(row.File, func(t *testing.T) {
			src := frontendDoc(t, "upstream", filepath.FromSlash(row.File))
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != row.SHA256 {
				t.Fatal("the pinned file was changed")
			}
			lines, _, err := sharedLines(row.File, src)
			if errors.Is(err, errRefused) {
				if row.Group != "open" {
					_, why := checkOnly(row.File, src)
					t.Fatalf("refused: %v", why)
				}
				return
			}
			if !slices.Equal(lines, row.Lines) {
				t.Fatalf("type errors on lines %v, upstream on %v (%v)", lines, row.Lines, err)
			}
		})
	}
}

func checkOnly(name string, src []byte) (*feCheck, error) {
	f, err := parseGobra(token.NewFileSet(), filepath.Base(name), src)
	if err != nil {
		return nil, err
	}
	return feCheckFile(f)
}

// TestLegalFileHasNoTypeError: legal code must never get a type error.
func TestLegalFileHasNoTypeError(t *testing.T) {
	for _, name := range []string{"legal.gobra", "values.gobra", "hiding.gobra", "swapped_return.gobra"} {
		c, err := checkOnly(name, frontendDoc(t, "own", name))
		if err != nil {
			t.Fatalf("%s was refused: %v", name, err)
		}
		if err := c.err(); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// TestErrorsWithARefusedConstruct: a list of errors is final only if the whole
// file was understood.
func TestErrorsWithARefusedConstruct(t *testing.T) {
	if _, _, err := sharedLines("m.gobra", frontendDoc(t, "own", "error_and_unknown.gobra")); !errors.Is(err, errRefused) {
		t.Fatalf("got %v, want a refusal", err)
	}
}

func TestReturnThatReadsAnAssignedResult(t *testing.T) {
	if _, _, err := sharedLines("s.gobra", frontendDoc(t, "own", "swapped_return.gobra")); !errors.Is(err, errRefused) {
		t.Fatalf("got %v, want a refusal", err)
	}
}

// TestLocalsGetNamesOfTheirOwn: the executor has one variable per name.
func TestLocalsGetNamesOfTheirOwn(t *testing.T) {
	c, err := checkOnly("h.gobra", frontendDoc(t, "own", "hiding.gobra"))
	if err != nil {
		t.Fatal(err)
	}
	if err := c.uniqueLocals(); err != nil {
		t.Fatal(err)
	}
	for fn, locals := range c.locals {
		seen := map[string]*feEntity{}
		for _, n := range locals {
			if seen[n.id.Name] != nil {
				t.Errorf("%s: two variables are named %s", fn.Name.Name, n.id.Name)
			}
			seen[n.id.Name] = n
		}
	}
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && c.uses[id] != nil && c.uses[id].id.Name != id.Name {
			t.Errorf("%s: a use of %s is named %s", c.f.at(id.Pos()), c.uses[id].id.Name, id.Name)
		}
		return true
	})
}

// TestArithmeticErrors: the lines that say "error" have one, and no other.
func TestArithmeticErrors(t *testing.T) {
	src := frontendDoc(t, "own", "arithmetic_errors.gobra")
	var want []int
	for i, line := range strings.Split(string(src), "\n") {
		if strings.HasSuffix(line, "// error") {
			want = append(want, i+1)
		}
	}
	if lines, _, err := sharedLines("a.gobra", src); !slices.Equal(lines, want) {
		t.Fatalf("type errors on lines %v, want %v (%v)", lines, want, err)
	}
}

// TestInvalidWithoutAReason: a rule that says no and does not say why refuses the
// file (finding F28).
func TestInvalidWithoutAReason(t *testing.T) {
	c, err := checkOnly("h.gobra", frontendDoc(t, "own", "hiding.gobra"))
	if err != nil {
		t.Fatal(err)
	}
	if err := c.unexplained(); err != nil {
		t.Fatalf("a file without errors: %v", err)
	}
	for _, d := range c.f.file.Decls {
		c.valid[d] = false
	}
	if c.unexplained() == nil {
		t.Error("a function that is not well-defined was accepted")
	}
	for _, d := range c.f.file.Decls {
		c.valid[d] = true
	}
	c.types[ast.NewIdent("x")] = feInvalid
	if c.unexplained() == nil {
		t.Error("an expression without a type was accepted")
	}
}

// TestMembersAreCounted: a predicate has to be in a function of the program
// (finding F29).
func TestMembersAreCounted(t *testing.T) {
	f, err := parseGobra(token.NewFileSet(), "p.gobra", []byte("package p\n\npred abstract(x int)\n\npred P(x int) {\n\tx > 0\n}\n"))
	if err != nil {
		t.Fatal(err)
	}
	c := &feCheck{f: f, covered: map[ast.Node][]string{}}
	if c.uncovered(map[string]bool{"P.formed()": true}) == nil {
		t.Error("a predicate that no lane named was accepted")
	}
	c.covers(f.file.Decls[1], "P.formed()")
	if c.uncovered(map[string]bool{}) == nil {
		t.Error("a predicate whose function is missing was accepted")
	}
	if err := c.uncovered(map[string]bool{"P.formed()": true}); err != nil {
		t.Error(err)
	}
}

// TestSameLinearCondition: a condition with a term is never the same (finding F27).
func TestSameLinearCondition(t *testing.T) {
	x, y := sliceRel("le", sliceAtom("x"), sliceNum(1)), sliceRel("le", sliceAtom("y"), sliceNum(1))
	for _, row := range []struct {
		a, b sliceBool
		same bool
	}{
		{x, x, true}, {x, y, false}, {sliceTrue, sliceTrue, true}, {sliceTrue, sliceFalse, false},
		{sliceAll(x, y), sliceAll(x, y), true}, {sliceAll(x, y), sliceAny(x, y), false},
		{sliceBool{op: "term"}, sliceBool{op: "term"}, false},
	} {
		if feSameLinear(row.a, row.b) != row.same {
			t.Errorf("%v and %v: want %v", row.a, row.b, row.same)
		}
	}
}

// TestUnreadNameRefuses: a name that a rule forgot to read is noticed (finding F30).
func TestUnreadNameRefuses(t *testing.T) {
	c, err := checkOnly("h.gobra", frontendDoc(t, "own", "hiding.gobra"))
	if err != nil {
		t.Fatal(err)
	}
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		if x, ok := n.(*ast.BinaryExpr); ok {
			if id, ok := x.X.(*ast.Ident); ok {
				delete(c.types, id)
				delete(c.uses, id)
			}
		}
		return true
	})
	if c.separate(); c.refused == nil {
		t.Error("a name without a meaning was accepted")
	}
}
