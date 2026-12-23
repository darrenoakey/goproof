package front

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"go/ast"
	"go/token"
	"math/big"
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

// TestTypingErrors: the lines that say "error" have one, and no other.
func TestTypingErrors(t *testing.T) {
	for _, name := range []string{"arithmetic_errors.gobra", "typing_errors.gobra"} {
		src := frontendDoc(t, "own", name)
		var want []int
		for i, line := range strings.Split(string(src), "\n") {
			if strings.HasSuffix(line, "// error") {
				want = append(want, i+1)
			}
		}
		if lines, _, err := sharedLines(name, src); !slices.Equal(lines, want) {
			t.Errorf("%s: type errors on lines %v, want %v (%v)", name, lines, want, err)
		}
	}
}

// TestThroughPointer: a promoted field behind an embedded pointer is in memory, one
// in an embedded struct is where the outer struct is.
func TestThroughPointer(t *testing.T) {
	inner := &feType{Kind: "named", Decl: &feDecl{Name: ast.NewIdent("A"), Under: &feType{Kind: "struct", Fields: []feFieldType{{Name: "x", Type: feInt}}}}}
	outer := func(embedded *feType) *feType {
		return &feType{Kind: "struct", Fields: []feFieldType{{Name: "A", Type: embedded, Embedded: true}, {Name: "y", Type: feInt}}}
	}
	c := &feCheck{}
	if !c.throughPointer(outer(&feType{Kind: "pointer", Elem: inner}), "x") {
		t.Error("x of an embedded pointer")
	}
	if c.throughPointer(outer(inner), "x") || c.throughPointer(outer(&feType{Kind: "pointer", Elem: inner}), "y") {
		t.Error("a field that is not behind a pointer")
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

// TestMutualRecursionIsRefused: only a function that calls itself directly is proved by
// induction.
func TestMutualRecursionIsRefused(t *testing.T) {
	src := frontendDoc(t, "own", "recursive_pure.gobra")
	if c, err := checkOnly("r.gobra", src); err != nil || c.err() != nil {
		t.Fatalf("the file has no error: %v", err)
	}
	if _, _, err := sharedLines("r.gobra", src); !errors.Is(err, errRefused) {
		t.Fatalf("got %v, want a refusal", err)
	}
}

// TestRewrittenNodeWithoutATypeRefuses: a node that the flow lane's rewriting made
// and did not type is noticed before anything is lowered.
func TestRewrittenNodeWithoutATypeRefuses(t *testing.T) {
	c, err := checkOnly("h.gobra", frontendDoc(t, "own", "hiding.gobra"))
	if err != nil {
		t.Fatal(err)
	}
	if err := errors.Join(c.uniqueLocals(), flowSharedFunctions(c), c.everyNodeTyped()); err != nil {
		t.Fatalf("a file that is typed: %v", err)
	}
	body := c.f.file.Decls[0].(*ast.FuncDecl).Body
	old := body.List
	for _, st := range []ast.Stmt{
		&ast.AssignStmt{Lhs: []ast.Expr{ast.NewIdent("x")}, Tok: token.ASSIGN, Rhs: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "1"}}},
		&ast.IncDecStmt{X: ast.NewIdent("x"), Tok: token.INC},
		&ast.DeclStmt{Decl: &ast.GenDecl{Tok: token.VAR, Specs: []ast.Spec{&ast.ValueSpec{Names: []*ast.Ident{ast.NewIdent("y")}, Type: ast.NewIdent("int")}}}},
	} {
		body.List = append(slices.Clone(old), st)
		if c.everyNodeTyped() == nil {
			t.Errorf("%T with untyped nodes was accepted", st)
		}
	}
}

// TestRangeWithManyVariables: the parser keeps them, since Gobra has a type error.
func TestRangeWithManyVariables(t *testing.T) {
	f, err := parseGobra(token.NewFileSet(), "r.gobra", []byte("package r\n\nfunc f(a [2]int) {\n\tfor i, j, k, l := range a {\n\t}\n}\n"))
	if err != nil {
		t.Fatal(err)
	}
	var seen []string
	f.feWalk(f.file, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			seen = append(seen, id.Name)
		}
		return true
	})
	for _, name := range []string{"i", "j", "k", "l"} {
		if !slices.Contains(seen, name) {
			t.Errorf("variable %s was not visited", name)
		}
	}
}

// TestHandlerOfAConstructWithParts: a construct with parts of its own goes to its
// handler before any of them is typed, and a part that the handler does not read
// refuses the file.
func TestHandlerOfAConstructWithParts(t *testing.T) {
	const key = "stmt:match"
	if feStmts[key] != nil {
		t.Skip("a lane has the rule for match")
	}
	src := []byte("package m\n\nfunc f(x int) {\n\tmatch x {\n\tcase y:\n\t}\n}\n")
	if _, err := checkOnly("m.gobra", src); err == nil {
		t.Fatal("a statement without a rule was accepted")
	}
	stem := feStems[key]
	defer func() { delete(feStmts, key); feStems[key] = stem }()
	called := false
	feStems[key] = true
	feStmts[key] = func(c *feCheck, sc *feScope, st ast.Stmt) {
		called = true
		if x := st.(*feStmt); len(c.types) != 0 && c.types[feUnparen(x.Args[0])] != nil {
			t.Error("a part was typed before the handler ran")
		}
	}
	if _, err := checkOnly("m.gobra", src); !called || err == nil {
		t.Fatalf("called: %v; a handler that reads nothing was accepted: %v", called, err)
	}
}

// TestNilTypes: a nil gets the type of its place, and none where there is no type.
func TestNilTypes(t *testing.T) {
	pointer, other := &feType{Kind: "pointer", Elem: feInt}, &feType{Kind: "slice", Elem: feBool}
	c := &feCheck{f: &feFile{specs: map[ast.Node]*feSpec{}}, types: map[ast.Expr]*feType{}, uses: map[*ast.Ident]*feEntity{}, nils: map[*ast.Ident]*feType{}}
	null := func() *ast.Ident { return ast.NewIdent("nil") }
	p, s := ast.NewIdent("p"), ast.NewIdent("s")
	c.uses[p], c.uses[s] = &feEntity{kind: "var", id: p, typ: pointer}, &feEntity{kind: "var", id: s, typ: other}
	c.types[p], c.types[s] = pointer, other
	left, right, assigned, inOld, alone, ghost := null(), null(), null(), null(), null(), null()
	c.f.file = &ast.File{Decls: []ast.Decl{&ast.FuncDecl{Name: ast.NewIdent("f"), Type: &ast.FuncType{}, Body: &ast.BlockStmt{List: []ast.Stmt{
		&ast.ExprStmt{X: &ast.BinaryExpr{X: left, Op: token.EQL, Y: p}},
		&ast.ExprStmt{X: &ast.BinaryExpr{X: s, Op: token.NEQ, Y: &ast.ParenExpr{X: right}}},
		&ast.AssignStmt{Lhs: []ast.Expr{p}, Tok: token.ASSIGN, Rhs: []ast.Expr{assigned}},
		&ast.ExprStmt{X: &ast.BinaryExpr{X: p, Op: token.EQL, Y: &feForm{Op: "old", Args: []ast.Expr{inOld}}}},
		&ast.ExprStmt{X: &ast.BinaryExpr{X: null(), Op: token.EQL, Y: alone}},
		&ast.ExprStmt{X: &feForm{Op: "===", Args: []ast.Expr{p, ghost}}},
	}}}}}
	c.nilTypes()
	for _, row := range []struct {
		id   *ast.Ident
		want *feType
	}{{left, pointer}, {right, other}, {assigned, pointer}, {inOld, pointer}, {alone, nil}, {ghost, nil}} {
		if got := c.nils[row.id]; got != row.want {
			t.Errorf("got %v, want %v", got, row.want)
		}
	}
}

// TestAllocationOnlyAsAWholeValue: the cells of an allocation reach the state after
// the statement, and one inside an expression stops the run.
func TestAllocationOnlyAsAWholeValue(t *testing.T) {
	const key = "literal"
	if feLowerings.Makes[key] != nil {
		t.Fatal("no literal makes memory")
	}
	feLowerings.Makes[key] = func(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
		return sliceNum(7), s.with("cell", sliceNum(1))
	}
	defer delete(feLowerings.Makes, key)
	one := &ast.BasicLit{Kind: token.INT, Value: "1"}
	x := ast.NewIdent("x")
	c := &feCheck{f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{}}, types: map[ast.Expr]*feType{one: feInt, x: feInt},
		uses: map[*ast.Ident]*feEntity{x: {kind: "var", id: x, typ: feInt}}, want: map[ast.Expr]*feType{}, asType: map[ast.Expr]bool{}, values: map[*feEntity]*big.Int{}}
	start := jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
	run := func() *jumpRun {
		return &jumpRun{jumpLane: &jumpLane{fset: c.f.fset}, lowering: feLowered{c: c}}
	}
	for _, st := range []ast.Stmt{
		&ast.AssignStmt{Lhs: []ast.Expr{x}, Tok: token.ASSIGN, Rhs: []ast.Expr{one}},
		&ast.AssignStmt{Lhs: []ast.Expr{ast.NewIdent("_")}, Tok: token.ASSIGN, Rhs: []ast.Expr{one}},
		&ast.ExprStmt{X: one},
	} {
		r, after := run(), jumpState{}
		if !(feLowered{c: c}).makeStatement(r, st, start, func(s jumpState) { after = s }) || r.err != nil {
			t.Fatalf("%T was not run: %v", st, r.err)
		}
		if _, ok := after.ints["cell"]; !ok {
			t.Errorf("%T lost the cells", st)
		}
	}
	r := run()
	if (feLowered{c: c}).value(r, one, start); r.err == nil {
		t.Error("an allocation inside an expression was evaluated")
	}
}

// TestFormsThatOnlyGobraReads: upstream's grammar has these, and Go's has not.
func TestFormsThatOnlyGobraReads(t *testing.T) {
	src := "package g\n\n" +
		"func f(ghost seq[int], x int, a, b bool, int) (y int) {\n" +
		"\tproof S{1}.res implements generic {\n\t\treturn S{1}.res(x)\n\t}\n" +
		"\tfor y = range(xs) with i0 {\n\t}\n" +
		"\tfor y = range(m); true; {\n\t}\n}\n"
	f, err := parseGobra(token.NewFileSet(), "g.gobra", []byte(src))
	if err != nil {
		t.Fatal(err)
	}
	fn := f.file.Decls[0].(*ast.FuncDecl)
	var names []string
	feParams(fn.Type.Params, func(p *ast.Field, id *ast.Ident) {
		name := "-"
		if id != nil {
			name = id.Name
		}
		if f.ghost[p] {
			name = "ghost " + name
		}
		names = append(names, name)
	})
	if want := []string{"ghost -", "x", "a", "b", "-"}; !slices.Equal(names, want) {
		t.Errorf("parameters %v, want %v", names, want)
	}
	if _, ok := fn.Body.List[1].(*ast.RangeStmt); !ok {
		t.Errorf("%T, want a range", fn.Body.List[1])
	}
	if _, ok := fn.Body.List[2].(*ast.ForStmt); !ok {
		t.Errorf("%T, want a loop with an init statement", fn.Body.List[2])
	}
}

// TestAddressOfALiteralHasItsOwnKey: &T{..} makes memory and &x does not.
func TestAddressOfALiteralHasItsOwnKey(t *testing.T) {
	lit, x := &ast.CompositeLit{}, ast.NewIdent("x")
	pair := &feType{Kind: "struct"}
	l := feLowered{c: &feCheck{types: map[ast.Expr]*feType{lit: pair, x: pair}}}
	of := func(e ast.Expr) []string { return l.keys(&ast.UnaryExpr{Op: token.AND, X: &ast.ParenExpr{X: e}}) }
	if got := of(lit); !slices.Equal(got, []string{"un:&lit:struct", "un:&lit"}) {
		t.Errorf("a literal has the keys %v", got)
	}
	if got := of(x); !slices.Equal(got, []string{"un:&:struct", "un:&"}) {
		t.Errorf("a variable has the keys %v", got)
	}
}

// TestPinnedParserErrors compares with upstream's annotations, as TestPinnedTypeErrors
// does. The two "open" files have an import, which the flow lane decides.
func TestPinnedParserErrors(t *testing.T) {
	var m struct {
		Rows []struct {
			File, SHA256, Group string
			Lines               []int `json:"parser_error_lines"`
		}
	}
	if err := json.Unmarshal(frontendDoc(t, "manifest_parser.json"), &m); err != nil {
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
			_, _, err := sharedLines(row.File, src)
			var syntax *RawParseErrors
			if !errors.As(err, &syntax) {
				if row.Group == "open" && errors.Is(err, errRefused) {
					return
				}
				t.Fatalf("got %v, want a syntax error", err)
			}
			var lines []int
			for _, d := range syntax.Diagnostics() {
				lines = append(lines, d.Position.Line)
			}
			if !slices.Equal(lines, row.Lines) {
				t.Fatalf("syntax errors on lines %v, upstream on %v", lines, row.Lines)
			}
		})
	}
}

// TestNoSyntaxErrorInDoubt: what Gobra may read in another way is refused, and what it
// can read is no syntax error.
func TestNoSyntaxErrorInDoubt(t *testing.T) {
	for _, body := range []string{
		"if x == T{1, } {\n\t}",                      // a literal for Gobra
		"assert rel(let a, b := 1, -2 in a, 0) == 1", // the comma of the let
		"y := [...]int{1, 2}",
		"##(--chop 2)\n\ty := x[]", // options may change what is read
	} {
		_, err := parseGobra(token.NewFileSet(), "d.gobra", []byte("package d\n\nfunc f() {\n\t"+body+"\n}\n"))
		var syntax *RawParseErrors
		if errors.As(err, &syntax) {
			t.Errorf("%s: %v", body, err)
		}
	}
}

// TestMemoryKeys: a place in the memory of a shared variable has no other key, and a
// write to it assigns no variable, so that a loop keeps the reference.
func TestMemoryKeys(t *testing.T) {
	inner := &feType{Kind: "struct", Fields: []feFieldType{{Name: "f", Type: feInt}}}
	array := &feType{Kind: "array", Elem: inner, Len: feNum(2)}
	c := &feCheck{f: &feFile{specs: map[ast.Node]*feSpec{}}, types: map[ast.Expr]*feType{}, uses: map[*ast.Ident]*feEntity{}}
	l := feLowered{c: c}
	variable := func(name string, t *feType, shared bool) *ast.Ident {
		id := ast.NewIdent(name)
		c.types[id], c.uses[id] = t, &feEntity{kind: "var", id: id, typ: t, shared: shared}
		return id
	}
	field := func(base ast.Expr) ast.Expr {
		sel := ast.NewIdent("f")
		x := &ast.SelectorExpr{X: base, Sel: sel}
		c.types[x], c.uses[sel] = feInt, &feEntity{kind: "field", id: sel, typ: feInt}
		return x
	}
	index := func(base ast.Expr) ast.Expr {
		x := &ast.IndexExpr{X: base, Index: &ast.BasicLit{Kind: token.INT, Value: "0"}}
		c.types[x] = inner
		return x
	}
	x, y := variable("x", array, true), variable("y", array, false)
	p := variable("p", &feType{Kind: "pointer", Elem: inner}, true)
	for _, row := range []struct {
		e    ast.Expr
		want string
	}{
		{x, "mem:name"}, {index(x), "mem:index"}, {field(index(x)), "mem:sel"}, {p, "mem:name"},
		{field(p), "sel:pointer"}, {field(index(y)), "sel:struct"},
	} {
		keys := l.keys(row.e)
		if keys[0] != row.want || strings.HasPrefix(row.want, "mem:") && len(keys) != 1 {
			t.Errorf("keys %v, want %s", keys, row.want)
		}
		name, known := c.assignedVariable(row.e)
		if want := map[bool]string{true: "y"}[row.want == "sel:struct"]; !known || name != want {
			t.Errorf("%s: assigns %q (known %v), want %q", row.want, name, known, want)
		}
	}
	// The executor must not take the target for a variable that a loop writes.
	write := &ast.AssignStmt{Lhs: []ast.Expr{x}, Tok: token.ASSIGN, Rhs: []ast.Expr{y}}
	fn := &ast.FuncDecl{Name: ast.NewIdent("f"), Type: &ast.FuncType{}, Body: &ast.BlockStmt{List: []ast.Stmt{write}}}
	c.locals = map[*ast.FuncDecl][]*feEntity{fn: {c.uses[x], c.uses[y]}}
	if err := c.sharedNames(); err != nil {
		t.Fatal(err)
	}
	if _, bare := write.Lhs[0].(*ast.Ident); bare || c.memory(write.Lhs[0]) != "mem:name" {
		t.Errorf("the target is %T", write.Lhs[0])
	}
	lost := ast.NewIdent("x")
	fn.Body.List = append(fn.Body.List, &ast.ExprStmt{X: lost})
	if c.sharedNames() == nil {
		t.Error("a name without its variable was accepted")
	}
}

// TestConvert: a value for a place of another type goes through the rule of that type,
// and stops the run if there is none.
func TestConvert(t *testing.T) {
	const kind = "test place"
	place := &feType{Kind: kind}
	e, x := &ast.BasicLit{Kind: token.INT, Value: "1"}, ast.NewIdent("x")
	c := &feCheck{f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{}}, types: map[ast.Expr]*feType{e: feInt}, want: map[ast.Expr]*feType{},
		uses: map[*ast.Ident]*feEntity{x: {kind: "var", id: x, typ: place}}, asType: map[ast.Expr]bool{}, values: map[*feEntity]*big.Int{}}
	assign := &ast.AssignStmt{Lhs: []ast.Expr{x}, Tok: token.ASSIGN, Rhs: []ast.Expr{e}}
	start := jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
	try := func() (*jumpRun, jumpState) {
		l, after := feLowered{c: c}, jumpState{}
		r := &jumpRun{jumpLane: &jumpLane{fset: c.f.fset}, lowering: l}
		if !l.convertStatement(r, assign, start, nil, func(s jumpState) { after = s }) {
			t.Fatal("the executor would store the value as it is")
		}
		return r, after
	}
	if r, _ := try(); r.err == nil {
		t.Error("a value was stored without a rule")
	}
	feLowerings.Convert[kind] = func(_ *jumpRun, v any, from, to *feType, _ token.Pos) any {
		if from != feInt || to != place {
			t.Errorf("from %v to %v", from, to)
		}
		return v.(sliceInt).add(41)
	}
	defer delete(feLowerings.Convert, kind)
	r, after := try()
	if n, ok := after.ints["x"].known(); r.err != nil || !ok || n != 42 {
		t.Errorf("got %v (%v), want 42", after.ints["x"], r.err)
	}
}
