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
	for _, name := range []string{"legal.gobra", "values.gobra", "hiding.gobra", "swapped_return.gobra", "recursive_types_legal.gobra", "late_names.gobra"} {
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
	for _, name := range []string{"arithmetic_errors.gobra", "typing_errors.gobra", "comparable_errors.gobra", "recursive_types.gobra", "literal_parameters.gobra"} {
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
		"y := func()(f())(1)",      // a conversion for Gobra
		"{ const x }",
		"y := []func()(f())(1)", // T51: the same conversion behind another type
		"y := map[int]func()(f())(1)",
		"y := chan func()(f())(1)",
		"y := [2]func()(f())(1)",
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

// TestSharedNamesOfThisPackage: the map of names declared with @ is common to all
// packages of a run; one in a body that was taken away refuses nothing, and one that is
// still there and is no local variable does.
func TestSharedNamesOfThisPackage(t *testing.T) {
	gone, here := ast.NewIdent("gone"), ast.NewIdent("here")
	c := &feCheck{uses: map[*ast.Ident]*feEntity{}, f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{}, shared: map[*ast.Ident]bool{gone: true},
		file: &ast.File{Decls: []ast.Decl{&ast.FuncDecl{Name: ast.NewIdent("f"), Type: &ast.FuncType{Params: &ast.FieldList{List: []*ast.Field{{Names: []*ast.Ident{here}, Type: ast.NewIdent("int")}}}}}}}}}
	if err := c.sharedNames(); err != nil {
		t.Errorf("a name that the package has not: %v", err)
	}
	c.f.shared[here], c.uses[here] = true, &feEntity{kind: "param", id: here, shared: true}
	if c.sharedNames() == nil {
		t.Error("a shared parameter was accepted")
	}
}

// TestGhostTypeOfAnotherPackage: q.T is ghost if T is declared so.
func TestGhostTypeOfAnotherPackage(t *testing.T) {
	name := ast.NewIdent("T")
	q := &ast.SelectorExpr{X: ast.NewIdent("q"), Sel: name}
	for _, ghost := range []bool{true, false} {
		c := &feCheck{f: &feFile{fset: token.NewFileSet()}, uses: map[*ast.Ident]*feEntity{name: {kind: "type", id: name, ghost: ghost}}}
		s := &feSeparation{feCheck: c}
		if s.typeGhost(&ast.StarExpr{X: q}) != ghost || c.refused != nil {
			t.Errorf("ghost %v: %v", ghost, c.refused)
		}
	}
}

// TestCycleThroughAnInterface: a call of an interface's method may run any method of that
// name, so a function that is reached that way calls itself.
func TestCycleThroughAnInterface(t *testing.T) {
	c := &feCheck{f: &feFile{specs: map[ast.Node]*feSpec{}}, uses: map[*ast.Ident]*feEntity{}, asType: map[ast.Expr]bool{}, methods: map[*feDecl]map[string]*feEntity{}}
	declare := func(kind, name string, recv bool, calls ...*feEntity) *feEntity {
		fn := &ast.FuncDecl{Name: ast.NewIdent(name), Type: &ast.FuncType{}, Body: &ast.BlockStmt{}}
		if recv {
			fn.Recv = &ast.FieldList{List: []*ast.Field{{Type: ast.NewIdent("T")}}}
		}
		for _, callee := range calls {
			id := ast.NewIdent(callee.fn.Name.Name)
			c.uses[id] = callee
			fn.Body.List = append(fn.Body.List, &ast.ExprStmt{X: &ast.CallExpr{Fun: id}})
		}
		return &feEntity{kind: kind, id: fn.Name, fn: fn, spec: &feSpec{}}
	}
	wanted := declare("method", "m", false)
	wanted.fn.Body = nil
	g := declare("func", "g", false, wanted)
	f := declare("func", "f", false, g)
	if c.reaches(g.fn, f.fn, false) {
		t.Error("nothing implements the interface yet")
	}
	c.methods[&feDecl{}] = map[string]*feEntity{"m": declare("method", "m", true, f), "other": declare("method", "other", true)}
	if !c.reaches(g.fn, f.fn, false) || !c.reaches(f.fn, f.fn, false) {
		t.Error("the way back through the interface was not seen")
	}
}

// TestValueForAPlace: x.f = y converts y, or stops, before the handler of the place reads it.
func TestValueForAPlace(t *testing.T) {
	const kind, key = "test place", "assign:sel:pointer"
	if feLowerings.Stmts[key] != nil || feLowerings.Convert[kind] != nil {
		t.Skip("a lane has this key; its own tests cover it")
	}
	p, f, e := ast.NewIdent("p"), ast.NewIdent("f"), &ast.BasicLit{Kind: token.INT, Value: "1"}
	sel := &ast.SelectorExpr{X: p, Sel: f}
	c := &feCheck{f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{}}, uses: map[*ast.Ident]*feEntity{}, asType: map[ast.Expr]bool{}, want: map[ast.Expr]*feType{},
		values: map[*feEntity]*big.Int{}, types: map[ast.Expr]*feType{e: feInt, p: {Kind: "pointer", Elem: feInt}, sel: {Kind: kind}}}
	l, start := feLowered{c: c}, jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
	var got sliceInt
	feLowerings.Stmts[key] = func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
		id, ok := st.(*ast.AssignStmt).Rhs[0].(*ast.Ident)
		if !ok {
			t.Fatal("the value was not converted")
		}
		got = s.ints[id.Name]
		next(s)
	}
	defer delete(feLowerings.Stmts, key)
	try := func() (*jumpRun, int) {
		r, after := &jumpRun{jumpLane: &jumpLane{fset: c.f.fset}, lowering: l}, -1
		l.statement(r, &ast.AssignStmt{Lhs: []ast.Expr{sel}, Tok: token.ASSIGN, Rhs: []ast.Expr{e}}, start, nil, func(s jumpState) { after = len(s.ints) })
		return r, after
	}
	if r, _ := try(); r.err == nil {
		t.Error("a value of another form was stored without a rule")
	}
	feLowerings.Convert[kind] = func(_ *jumpRun, v any, _, _ *feType, _ token.Pos) any { return v.(sliceInt).add(41) }
	defer delete(feLowerings.Convert, kind)
	r, after := try()
	if n, ok := got.known(); r.err != nil || !ok || n != 42 || after != 0 {
		t.Errorf("got %v (%v), %d variables left", got, r.err, after)
	}
}

// TestReceiverOfAProof: only a declared method needs a declared type.
func TestReceiverOfAProof(t *testing.T) {
	for src, wrong := range map[string]bool{
		"package r\n\nT implements I {\n\t(x int) m() {\n\t}\n}\n": false,
		"package r\n\nfunc (x int) m() {\n}\n":                     true,
	} {
		_, err := parseGobra(token.NewFileSet(), "r.gobra", []byte(src))
		var syntax *RawParseErrors
		if errors.As(err, &syntax) != wrong {
			t.Errorf("%s: %v", src, err)
		}
	}
}

// TestFirstSyntaxError: an error at a number does not hide one before it.
func TestFirstSyntaxError(t *testing.T) {
	for body, line := range map[string]int{"y := x[]\n\tz := 0b2": 4, "z := 0 2\n\ty := x[]": 4, "y := x\n\tz := 1 f": 5} {
		_, err := parseGobra(token.NewFileSet(), "f.gobra", []byte("package f\n\nfunc f() {\n\t"+body+"\n}\n"))
		var syntax *RawParseErrors
		if !errors.As(err, &syntax) || syntax.issues[0].Position.Line != line {
			t.Errorf("%q: %v, want line %d", body, err, line)
		}
	}
}

// TestRevealThenUse: reveal f(x).y reveals the call and selects from its result.
func TestRevealThenUse(t *testing.T) {
	f, err := parseGobra(token.NewFileSet(), "r.gobra", []byte("package r\n\nfunc g() {\n\ty := reveal p.f(x).y[2]\n}\n"))
	if err != nil {
		t.Fatal(err)
	}
	e := f.file.Decls[0].(*ast.FuncDecl).Body.List[0].(*ast.AssignStmt).Rhs[0]
	index, ok := e.(*ast.IndexExpr)
	if !ok {
		t.Fatalf("%T, want an index", e)
	}
	sel, ok := index.X.(*ast.SelectorExpr)
	if !ok || feOp(sel.X) != "reveal" {
		t.Fatalf("%T, want a selection from a revealed call", index.X)
	}
	if _, err := parseGobra(token.NewFileSet(), "r.gobra", []byte("package r\n\nfunc g() {\n\ty := reveal f(x).g(y).z\n}\n")); err == nil {
		t.Error("two calls: which one is revealed is not clear")
	}
}

// TestSyntaxErrorBesideAFunctionType: only the results of a function type in an
// expression are in doubt, not what stands before or after it.
func TestSyntaxErrorBesideAFunctionType(t *testing.T) {
	for _, body := range []string{"y := []]int{}", "y := []func(){}\n\tz := x[]", "var y []func()(])"} {
		_, err := parseGobra(token.NewFileSet(), "f.gobra", []byte("package f\n\nfunc f() {\n\t"+body+"\n}\n"))
		var syntax *RawParseErrors
		if !errors.As(err, &syntax) {
			t.Errorf("%q: got %v, want a syntax error", body, err)
		}
	}
}

// TestComparableThroughACircle: a struct can have itself behind an embedded pointer. The
// question ends, and finds a slice wherever it is in the circle.
func TestComparableThroughACircle(t *testing.T) {
	named := func(name string) *feType {
		return &feType{Kind: "named", Decl: &feDecl{Name: ast.NewIdent(name)}}
	}
	circle := func(last *feType) *feType {
		outer, inner := named("Outer"), named("Inner")
		outer.Decl.Under = &feType{Kind: "struct", Fields: []feFieldType{{Name: "Inner", Type: &feType{Kind: "pointer", Elem: inner}, Embedded: true}}}
		inner.Decl.Under = &feType{Kind: "struct", Fields: []feFieldType{
			{Name: "Outer", Type: &feType{Kind: "pointer", Elem: outer}, Embedded: true}, {Name: "outer", Type: outer}, {Name: "last", Type: last}}}
		return outer
	}
	if !feComparableType(circle(feInt)) {
		t.Error("nothing in the circle forbids ==")
	}
	if feComparableType(circle(&feType{Kind: "slice", Elem: feInt})) {
		t.Error("the slice was not found")
	}
}

// TestComparableWithBlankFields: no field named _ hides another one.
func TestComparableWithBlankFields(t *testing.T) {
	blank := func(ts ...*feType) *feType {
		out := &feType{Kind: "struct"}
		for _, f := range ts {
			out.Fields = append(out.Fields, feFieldType{Name: "_", Type: f})
		}
		return out
	}
	slice := &feType{Kind: "slice", Elem: feInt}
	inner := &feType{Kind: "named", Decl: &feDecl{Name: ast.NewIdent("Inner"), Under: blank(slice, feInt)}}
	outer := blank(feInt)
	outer.Fields = append(outer.Fields, feFieldType{Name: "Inner", Type: &feType{Kind: "pointer", Elem: inner}, Embedded: true})
	for _, s := range []*feType{blank(slice, feInt), blank(feInt, slice), outer} {
		if feComparableType(s) {
			t.Errorf("%s has a slice", s)
		}
	}
	if !feComparableType(blank(feInt, feInt)) {
		t.Error("two integers are comparable")
	}
}

// TestRecursiveTypesThatAreRefused: the type has no end, or Gobra says so where Go does
// not, or Gobra itself does not end. No error may be reported, and no walk over the type
// may start: a stack overflow ends the program (finding T59).
func TestRecursiveTypesThatAreRefused(t *testing.T) {
	const use = "\nfunc f(a, b S) (ok bool) {\n\tok = a == b\n}\n"
	for name, src := range map[string]string{
		"itself":                              "type S S\n",
		"two names":                           "type S T\n\ntype T S\n",
		"an array of itself":                  "type S [2]S\n",
		"an array of arrays":                  "type S struct {\n\ta [2][2]S\n}\n",
		"a name for an array":                 "type S struct {\n\tx T\n}\n\ntype T [2]S\n",
		"an array of structs":                 "type S struct {\n\ta [2]struct {\n\t\tx S\n\t}\n}\n",
		"a map key, before the end":           "type M map[S]int\n\ntype S struct {\n\ta [2][2]S\n}\n",
		"embedded":                            "type S struct {\n\tT\n}\n\ntype T struct {\n\tS\n}\n",
		"embedded pointer, legal Go":          "type S struct {\n\t*S\n}\n",
		"embedded pointer beside a field, Z4": "type S struct {\n\t*S\n\tv int\n}\n",
		"through an embedded pointer":         "type S struct {\n\t*T\n}\n\ntype T struct {\n\tx S\n}\n",
		"a key that Gobra compares for ever":  "type S struct {\n\tx S\n}\n\ntype M map[S]int\n",
		"a ghost struct":                      "ghost type S ghost struct {\n\tx S\n}\n",
		"a sequence of itself, P21":           "ghost type S seq[S]\n",
		"an option of itself":                 "ghost type S option[S]\n",
		"a dictionary of itself":              "ghost type S dict[int]S\n",
		"keys of a dictionary":                "ghost type S dict[S]int\n",
		"two names and a set":                 "ghost type S set[T]\n\nghost type T mset[S]\n",
		"an array of sequences":               "ghost type S [2]seq[S]\n",
		"through a struct without a name, S1": "ghost type S seq[struct{ parts S }]\n",
		"the same with two names":             "ghost type S option[struct{ parts T }]\n\nghost type T set[S]\n",
		"a struct in a struct":                "ghost type S dict[int]struct{ a struct{ b [2]S } }\n",
		"one is reported, one is not":         "type R struct {\n\tr R\n}\n\ntype S [2]S\n",
	} {
		for _, src := range []string{src, src + use} {
			if c, err := checkOnly("r.gobra", []byte("package r\n\n"+src)); err == nil {
				t.Errorf("%s: accepted, with the errors %v", name, c.err())
			}
		}
	}
}

// TestClosureCallIsExecutable: f(5) as spec is a statement (Executability.scala:22), and
// f implements spec is none (finding T60). The rules for both forms are replaced: a file
// with such a call is still refused later, which would hide the answer.
func TestClosureCallIsExecutable(t *testing.T) {
	for _, key := range []string{"form:as", "form:implements"} {
		old, had := feExprs[key]
		defer func() {
			if delete(feExprs, key); had {
				feExprs[key] = old
			}
		}()
		feExprs[key] = func(*feCheck, *feScope, ast.Expr) *feType { return feNoResult }
	}
	use := &feSpecUse{fn: ast.NewIdent("spec")}
	call := &ast.CallExpr{Fun: ast.NewIdent("f"), Args: []ast.Expr{&ast.BasicLit{Kind: token.INT, Value: "5"}}}
	for _, row := range []struct {
		e    ast.Expr
		fine bool
	}{
		{&feForm{Op: "as", Args: []ast.Expr{call}, Extra: use}, true},
		{&ast.ParenExpr{X: &feForm{Op: "as", Args: []ast.Expr{call}, Extra: use}}, true},
		{&feForm{Op: "implements", Args: []ast.Expr{ast.NewIdent("f")}, Extra: use}, false},
	} {
		c := &feCheck{f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{}}, types: map[ast.Expr]*feType{}, want: map[ast.Expr]*feType{},
			asType: map[ast.Expr]bool{}, within: map[ast.Node]bool{}, uses: map[*ast.Ident]*feEntity{}, valid: map[ast.Node]bool{}}
		if c.statement(&feScope{}, &ast.ExprStmt{X: row.e}); c.refused != nil || (len(c.issues) == 0) != row.fine {
			t.Errorf("%s: errors %v, refused %v", feOp(row.e), c.issues, c.refused)
		}
	}
}

// TestClosureCallStaysRefused: Gobra has a rule for ghost arguments of a closure call
// (ghostAssignableToClosureCall) that is not modelled, also if the call is a statement.
func TestClosureCallStaysRefused(t *testing.T) {
	f, spec, five := ast.NewIdent("f"), ast.NewIdent("spec"), &ast.BasicLit{Kind: token.INT, Value: "5"}
	call := &ast.CallExpr{Fun: f, Args: []ast.Expr{five}}
	as := &feForm{Op: "as", Args: []ast.Expr{call}, Extra: &feSpecUse{fn: spec}}
	c := &feCheck{f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{}}, asType: map[ast.Expr]bool{}, within: map[ast.Node]bool{}, uses: map[*ast.Ident]*feEntity{},
		types: map[ast.Expr]*feType{f: feInt, spec: feInt, five: feInt, call: feInt, as: feInt}}
	s := &feSeparation{feCheck: c, done: map[ast.Node]bool{}, elses: map[*ast.IfStmt]bool{}}
	if s.holds(as); c.refused == nil {
		t.Error("a closure call went through ghost separation without its rule")
	}
}

// TestConditionalWildcardIsRefused: only decreases _ without a condition, alone, asks
// nothing of the calls. The others must not pass for it.
func TestConditionalWildcardIsRefused(t *testing.T) {
	for _, measure := range []string{"decreases _ if n > 0", "decreases n if n >= 0\ndecreases _ if n < 0", "decreases _ if n < 0\ndecreases n if n >= 0"} {
		src := "package w\n\nfunc g() {\n}\n\n" + measure + "\nfunc f(n int) {\n\tg()\n}\n"
		if _, _, err := sharedLines("w.gobra", []byte(src)); !errors.Is(err, errRefused) {
			t.Errorf("%q: got %v, want a refusal", measure, err)
		}
	}
}

// TestOrderOfAnInterfaceCall: Viper asks whether the call ends, then whether the receiver
// is nil, then for the requires of the method (finding X3).
func TestOrderOfAnInterfaceCall(t *testing.T) {
	const isNil = "the receiver is nil"
	old := feLowerings.Through
	defer func() { feLowerings.Through = old }()
	feLowerings.Through = func(r *jumpRun, _ *ast.CallExpr, _ *feEntity, _, in jumpState) (jumpState, bool) {
		return r.check(in, sliceRel("eq", sliceAtom("i"), sliceNum(1)), isNil, token.Position{})
	}
	bare := []feMeasure{{}}
	for _, row := range []struct {
		name           string
		caller, callee []feMeasure
		want           []string
	}{
		{"the method may not end", bare, nil, []string{gobraReason + "function_termination_error"}},
		{"the method ends", bare, bare, []string{isNil, feCallReason}},
		{"nothing is promised", nil, nil, []string{isNil, feCallReason}},
		{"it is assumed", []feMeasure{{wildcard: true}}, nil, []string{isNil, feCallReason}},
	} {
		never := ast.NewIdent("false")
		m := &feEntity{kind: "method", fn: &ast.FuncDecl{Name: ast.NewIdent("m"), Type: &ast.FuncType{}},
			spec: &feSpec{measures: row.callee, clauses: []feClause{{kind: "requires", expr: never}}}}
		caller := &ast.FuncDecl{Name: ast.NewIdent("f"), Type: &ast.FuncType{}, Body: &ast.BlockStmt{}}
		i, sel := ast.NewIdent("i"), ast.NewIdent("m")
		fun := &ast.SelectorExpr{X: i, Sel: sel}
		c := &feCheck{f: &feFile{fset: token.NewFileSet(), specs: map[ast.Node]*feSpec{caller: {measures: row.caller}}},
			uses: map[*ast.Ident]*feEntity{sel: m}, asType: map[ast.Expr]bool{}, types: map[ast.Expr]*feType{never: feBool}}
		l := feLowered{c: c, fn: caller}
		r := &jumpRun{jumpLane: &jumpLane{fset: c.f.fset}, lowering: l, deps: map[string]bool{}}
		start := jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
		l.call(r, &ast.CallExpr{Fun: fun}, m, start, func(jumpState, []any) { t.Errorf("%s: the call went on", row.name) })
		var got []string
		for _, p := range r.points {
			got = append(got, p.Reason)
		}
		if r.err != nil || !slices.Equal(got, row.want) {
			t.Errorf("%s: asked %q (%v), want %q", row.name, got, r.err, row.want)
		}
	}
}

// TestNamesOfMethods: methods of T, *T and gpointer[T], and a function, have names of
// their own (finding T70). Methods of one name for one T are refused earlier, by the
// checker.
func TestNamesOfMethods(t *testing.T) {
	c := &feCheck{f: &feFile{file: &ast.File{Name: ast.NewIdent("p")}}}
	ghost := func(name string) ast.Expr {
		return &feForm{Op: "gpointer", Args: []ast.Expr{ast.NewIdent(name)}}
	}
	seen := map[string]int{}
	for i, recv := range []ast.Expr{nil, ast.NewIdent("A"), &ast.StarExpr{X: ast.NewIdent("A")}, ghost("A"), ghost("B"), &ast.ParenExpr{X: ghost("C")}} {
		fn := &ast.FuncDecl{Name: ast.NewIdent("same"), Type: &ast.FuncType{}}
		if recv != nil {
			fn.Recv = &ast.FieldList{List: []*ast.Field{{Type: recv}}}
		}
		name := c.functionName(fn)
		if j, had := seen[name]; had {
			t.Errorf("receivers %d and %d: both are named %s", j, i, name)
		}
		seen[name] = i
	}
}

// TestStructTypeWithoutAName: it has the methods of what it embeds, as a declared struct
// type has (findings V4 and S5; pastPromotions, MemberResolution.scala:241-260).
func TestStructTypeWithoutAName(t *testing.T) {
	const decls = "package p\n\ntype I interface {\n\tm() (r int)\n}\n\ntype B struct{}\n\nfunc (b B) m() (r int) {\n\treturn 1\n}\n\ntype D struct {\n\tB\n}\n\ntype N struct{}\n\ntype P *D\n\n"
	for body, legal := range map[string]bool{
		"var i I = struct{ B }{B{}}":          true,
		"var i I = struct{ D }{D{}}":          true,
		"var x struct{ B }\n\ty := x.m()":     true,
		"var i I = struct{ N }{N{}}":          false,
		"var i I = struct{ b B }{B{}}":        false,
		"var x struct{ N }\n\ty := x.m()":     false,
		"var x struct{ B }\n\ty := x.other()": false,
		// One pointer is followed and no second one (finding S5).
		"var p *D\n\tvar i I = p":            true,
		"var p **D\n\tvar i I = p":           false,
		"var p *P\n\tvar i I = p":            false,
		"var p *struct{ B }\n\tvar i I = p":  true,
		"var p **struct{ B }\n\tvar i I = p": false,
		"var p **D\n\ty := p.m()":            false,
		"var p *P\n\ty := p.m()":             false,
	} {
		c, err := checkOnly("p.gobra", []byte(decls+"func f() {\n\t"+body+"\n}\n"))
		if err != nil {
			t.Errorf("%s: refused: %v", body, err)
		} else if got := c.err(); (got == nil) != legal {
			t.Errorf("%s: type errors %v, legal: %v", body, got, legal)
		}
	}
}

// TestNamesLookedUpLast: a constructor or a domain function is no duplicate of another
// member (finding E1). What a name means that two types declare was not read, so its use is
// refused; so is a domain function that shares the name that Gobra gives a function.
func TestNamesLookedUpLast(t *testing.T) {
	const x = "ghost type X adt {\n\tA { a int }\n\tB {}\n}\n"
	const domain = "ghost type D domain {\n\tfunc g(D) int\n}\n"
	for _, row := range []struct {
		name, src string
		lines     []int
		refused   bool
	}{
		{"a type", x + "type A int\nfunc f() {\n\tvar y A = 1\n\tghost z := B{}\n}\n", nil, false},
		{"two types with one constructor", x + "ghost type Y adt {\n\tA {}\n}\n", nil, false},
		{"its use", x + "ghost type Y adt {\n\tA {}\n}\nfunc f() {\n\tghost z := A{}\n}\n", nil, true},
		{"two functions", x + "func h() {\n}\nfunc h() {\n}\n", []int{7, 9}, false},
		{"two functions and a constructor", x + "func A() {\n}\nfunc A() {\n}\n", nil, true},
		{"two clauses", "ghost type X adt {\n\tA {}\n\tA {}\n}\n", []int{3}, false},
		{"a domain function", domain + "func f() {\n}\n", nil, false},
		{"a domain function and a function", domain + "func g() {\n}\n", nil, true},
		{"a domain function and a type", domain + "type g int\n", nil, false},
		{"two domains", domain + "ghost type E domain {\n\tfunc g(E) int\n}\n", nil, true},
		{"a constructor behind a function", x + "func A() {\n}\nfunc f() {\n\tghost z := A{}\n}\n", nil, true},
	} {
		c, err := checkOnly("p.gobra", []byte("package p\n\n"+row.src))
		if (err != nil) != row.refused {
			t.Errorf("%s: refused: %v, want %v", row.name, err, row.refused)
		}
		if err != nil {
			continue
		}
		var lines []int
		for _, i := range c.issues {
			lines = append(lines, i.Position.Line)
		}
		if slices.Sort(lines); !slices.Equal(slices.Compact(lines), row.lines) {
			t.Errorf("%s: type errors in lines %v, want %v", row.name, lines, row.lines)
		}
	}
}

// TestDotImportComesBeforeAConstructor: level1 and level3 of NameResolution.scala.
func TestDotImportComesBeforeAConstructor(t *testing.T) {
	own, other := &feEntity{kind: "constructor", id: ast.NewIdent("A"), late: true}, &feEntity{kind: "func", id: ast.NewIdent("A")}
	links := &flowLinks{imports: []*flowImport{{name: ".", unit: &flowUnit{check: &feCheck{pkg: map[string]*feEntity{"A": other}}}}}}
	c := &feCheck{f: &feFile{fset: token.NewFileSet()}, pkg: map[string]*feEntity{"A": own}, links: links}
	if got := c.lookup("A"); got != other {
		t.Errorf("got the %s", got.kind)
	}
	if links.imports = nil; c.lookup("A") != own {
		t.Error("the constructor was not found")
	}
}
