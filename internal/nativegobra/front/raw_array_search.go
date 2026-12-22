package front

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
)

// Disjoint from array initialization: this raw lane models closed procedures
// with array induction, a read-only existential-prefix search, and a final
// assertion. It never selects by source path or particular constants.
func rawArraySearchStart(ts []rawToken) bool {
	hasInvariant, hasExists := false, false
	for _, t := range ts {
		if t.tok == token.IDENT {
			hasInvariant = hasInvariant || t.lit == "invariant"
			hasExists = hasExists || t.lit == "exists"
		}
	}
	return hasInvariant && hasExists
}

type searchAnnotationTable struct {
	loops   map[int][]specification
	asserts map[int]specification
}

func extractSearchAnnotations(src []byte, ts []rawToken) ([]byte, searchAnnotationTable, error) {
	out := searchAnnotationTable{map[int][]specification{}, map[int]specification{}}
	body := bytes.Clone(src)
	depth := 0
	var pending []specification
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		annotation := t.tok == token.IDENT && (t.lit == "invariant" || t.lit == "decreases" || t.lit == "assert")
		loopAnnotation := annotation && t.lit != "assert"
		if len(pending) > 0 && t.tok != token.FOR && t.tok != token.SEMICOLON && !loopAnnotation {
			return nil, out, unsupported(pending[0].pos, "search loop annotations must immediately precede their for")
		}
		if annotation {
			if depth != 1 || i == 0 || (ts[i-1].tok != token.SEMICOLON && ts[i-1].tok != token.LBRACE) {
				return nil, out, unsupported(t.pos, "search annotations require a standalone function-body statement")
			}
			j := i + 1
			for j < len(ts) && ts[j].tok != token.SEMICOLON && ts[j].tok != token.EOF {
				if ts[j].pos.Line != t.pos.Line {
					return nil, out, unsupported(t.pos, "search annotations must occupy one line")
				}
				j++
			}
			if j == i+1 || j == len(ts) || ts[j].tok != token.SEMICOLON || ts[j].lit != "\n" {
				return nil, out, unsupported(t.pos, "invalid raw search annotation")
			}
			text := strings.TrimSpace(string(src[t.pos.Offset+len(t.lit) : ts[j].pos.Offset]))
			if len(text) > 1024 || strings.Contains(text, "//") || strings.Contains(text, "/*") {
				return nil, out, unsupported(t.pos, "unsupported search annotation text")
			}
			q := specification{kind: t.lit, arg: text, pos: t.pos}
			for k := t.pos.Offset; k < ts[j].pos.Offset; k++ {
				body[k] = ' '
			}
			if t.lit == "assert" {
				body[t.pos.Offset] = ';'
				out.asserts[t.pos.Offset] = q
			} else {
				pending = append(pending, q)
			}
			i = j
			continue
		}
		switch t.tok {
		case token.FOR:
			if len(pending) > 0 {
				out.loops[t.pos.Offset] = pending
				pending = nil
			}
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
		}
	}
	if len(pending) > 0 {
		return nil, out, unsupported(pending[0].pos, "detached raw search loop annotations")
	}
	return body, out, nil
}

func loadRawArraySearch(name string, src []byte, ts []rawToken, opts RawOptions) (*Program, error) {
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(ts[0].pos, "raw array search requires mathematical integer mode")
	}
	body, spec, err := extractSearchAnnotations(src, ts)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	if len(file.Decls) == 0 || len(file.Decls) > 12 {
		return nil, unsupported(pos(file.Pos()), "search declaration count outside admitted shape")
	}
	// Represent only real source reads to Go's unused-local check. The
	// assertions are independently parsed for the verifier, not executed.
	restore := map[*ast.BlockStmt][]ast.Stmt{}
	for _, d := range file.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok || f.Body == nil {
			return nil, unsupported(pos(d.Pos()), "raw array search requires ordinary procedure bodies")
		}
		list := append([]ast.Stmt(nil), f.Body.List...)
		for i, st := range list {
			q, ok := spec.asserts[pos(st.Pos()).Offset]
			if !ok {
				continue
			}
			flag, _, err := searchAssertionParts(q)
			if err != nil {
				return nil, err
			}
			at := st.Pos()
			list[i] = &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{Name: "_", NamePos: at}}, Tok: token.ASSIGN, TokPos: at, Rhs: []ast.Expr{&ast.Ident{Name: flag, NamePos: at}}}
		}
		restore[f.Body], f.Body.List = f.Body.List, list
	}
	info := typeInfo()
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", "amd64")}
	_, err = cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	for b, list := range restore {
		b.List = list
	}
	if err != nil {
		return nil, err
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, d := range file.Decls {
		f, err := lowerArraySearch(d.(*ast.FuncDecl), spec, info, pos)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	if len(spec.asserts)+len(spec.loops) != 0 {
		return nil, unsupported(pos(file.Pos()), "detached or unchecked raw search annotation")
	}
	return p, nil
}

func searchAssertionParts(q specification) (string, string, error) {
	flag, right, ok := strings.Cut(q.arg, "==")
	flag, right = strings.TrimSpace(flag), strings.TrimSpace(right)
	if !ok || !validQuantName(flag) || len(right) < 2 || right[0] != '(' || right[len(right)-1] != ')' {
		return "", "", unsupported(q.pos, "search assertion must equate a Boolean flag with an existential expression")
	}
	return flag, strings.TrimSpace(right[1 : len(right)-1]), nil
}

type searchLoop struct {
	index string
	loop  *ast.ForStmt
	bound token.Position
}

type searchBreak struct {
	match    int64
	assign   *Expr
	position token.Position
}

type searchProgram struct {
	function                      Function
	array, flag                   string
	length                        int64
	fill, search                  searchLoop
	initial                       *Expr
	needle                        int64
	invariant, assertion, measure token.Position
	branches                      []searchBreak
}

func lowerArraySearch(fn *ast.FuncDecl, specs searchAnnotationTable, info *types.Info, pos func(token.Pos) token.Position) (Function, error) {
	fail := func(p token.Pos, msg string) (Function, error) { return Function{}, unsupported(pos(p), "%s", msg) }
	if fn.Recv != nil || fn.Name.Name == "init" || fn.Name.Name == "_" || fn.Type.TypeParams != nil || fn.Type.Params.NumFields() != 0 || fn.Type.Results != nil || len(fn.Body.List) != 5 {
		return fail(fn.Pos(), "search requires a closed ordinary procedure, local array fill, flag, search loop, and final assertion")
	}
	p := searchProgram{function: Function{Name: fn.Name.Name, Position: pos(fn.Pos()), Mathematical: true, IndependentLinearGoals: true}}
	decl, ok := searchVar(fn.Body.List[0])
	if !ok || len(decl.Values) != 0 {
		return fail(fn.Body.List[0].Pos(), "search requires one fresh fixed-array local")
	}
	arrayVar, ok := info.Defs[decl.Names[0]].(*types.Var)
	if !ok {
		return fail(decl.Pos(), "array local has no resolved type")
	}
	a, ok := arrayVar.Type().(*types.Array)
	if !ok || a.Len() < 1 || a.Len() > 1024 || a.Elem() != types.Typ[types.Int] {
		return fail(decl.Pos(), "search requires a fixed int array of length 1 to 1024")
	}
	p.array, p.length = arrayVar.Name(), a.Len()
	fill, fa, err := checkSearchLoop(fn.Body.List[1], p.array, specs, info, pos)
	if err != nil {
		return Function{}, err
	}
	if len(fa) != 1 || len(fill.loop.Body.List) != 1 {
		return fail(fill.loop.For, "first loop requires only bounds invariant and one array store")
	}
	store, ok := fill.loop.Body.List[0].(*ast.AssignStmt)
	if !ok || store.Tok != token.ASSIGN || len(store.Lhs) != 1 || len(store.Rhs) != 1 || !searchIndex(store.Lhs[0], p.array, fill.index) || !searchFillValue(store.Rhs[0], fill.index) {
		return fail(fill.loop.Body.Pos(), "first loop store must initialize the current index with it or an integer literal")
	}
	p.fill = fill
	decl, ok = searchVar(fn.Body.List[2])
	if !ok || len(decl.Values) != 1 {
		return fail(fn.Body.List[2].Pos(), "search requires a fresh flag with Boolean initializer")
	}
	flag, ok := info.Defs[decl.Names[0]].(*types.Var)
	if !ok || flag.Type() != types.Typ[types.Bool] {
		return fail(decl.Pos(), "search flag must be Boolean")
	}
	b, ok := searchBool(decl.Values[0], info)
	if !ok {
		return fail(decl.Pos(), "search flag initializer must be a Boolean literal")
	}
	p.flag, p.initial = flag.Name(), truth(b)
	scan, sa, err := checkSearchLoop(fn.Body.List[3], p.array, specs, info, pos)
	if err != nil {
		return Function{}, err
	}
	if len(sa) < 2 || len(sa) > 3 || len(scan.loop.Body.List) < 1 || len(scan.loop.Body.List) > 8 {
		return fail(scan.loop.For, "search requires bounds and existential prefix invariant and one or more simple break tests")
	}
	if scan.index == p.flag {
		return fail(scan.loop.For, "search index cannot shadow the flag")
	}
	p.search, p.invariant = scan, sa[1].pos
	p.needle, err = parseSearchExistence(sa[1], p.flag, p.array, p.search.index, false)
	if err != nil {
		return Function{}, err
	}
	if len(sa) == 3 {
		measure, err := parser.ParseExpr(sa[2].arg)
		binary, ok := measure.(*ast.BinaryExpr)
		if sa[2].kind != "decreases" || err != nil || !ok || binary.Op != token.SUB || !searchExtent(binary.X, p.array) || !initName(binary.Y, scan.index) {
			return Function{}, unsupported(sa[2].pos, "only array extent minus index is supported as search measure")
		}
		p.measure = sa[2].pos
	}
	for _, stmt := range scan.loop.Body.List {
		b, err := checkSearchBreak(stmt, p.array, scan.index, p.flag, info, pos)
		if err != nil {
			return Function{}, err
		}
		p.branches = append(p.branches, b)
	}
	site := pos(fn.Body.List[4].Pos())
	q, ok := specs.asserts[site.Offset]
	if _, empty := fn.Body.List[4].(*ast.EmptyStmt); !ok || !empty {
		return fail(fn.Body.List[4].Pos(), "search requires one final existential assertion")
	}
	delete(specs.asserts, site.Offset)
	needle, err := parseSearchExistence(q, p.flag, p.array, "", true)
	if err != nil {
		return Function{}, err
	}
	if needle != p.needle {
		return Function{}, unsupported(q.pos, "prefix invariant and final assertion must search for the same value")
	}
	p.assertion = q.pos
	p.conditions(pos(store.Pos()))
	return p.function, nil
}

func searchVar(stmt ast.Stmt) (*ast.ValueSpec, bool) {
	x, ok := stmt.(*ast.DeclStmt)
	if !ok {
		return nil, false
	}
	d, ok := x.Decl.(*ast.GenDecl)
	if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
		return nil, false
	}
	v, ok := d.Specs[0].(*ast.ValueSpec)
	return v, ok && len(v.Names) == 1 && validQuantName(v.Names[0].Name)
}

func searchBool(x ast.Expr, info *types.Info) (bool, bool) {
	id, ok := ast.Unparen(x).(*ast.Ident)
	if !ok || (id.Name != "true" && id.Name != "false") || info.Uses[id] != types.Universe.Lookup(id.Name) {
		return false, false
	}
	return id.Name == "true", true
}

func searchFillValue(x ast.Expr, index string) bool {
	_, ok := initializerIntLiteral(x)
	return ok || initName(x, index)
}

func searchIndex(x ast.Expr, array, index string) bool {
	a, ok := ast.Unparen(x).(*ast.IndexExpr)
	return ok && initName(a.X, array) && initName(a.Index, index)
}

func searchExtent(x ast.Expr, array string) bool {
	c, ok := ast.Unparen(x).(*ast.CallExpr)
	return ok && (initName(c.Fun, "cap") || initName(c.Fun, "len")) && !c.Ellipsis.IsValid() && len(c.Args) == 1 && initName(c.Args[0], array)
}

func checkSearchLoop(stmt ast.Stmt, array string, specs searchAnnotationTable, info *types.Info, pos func(token.Pos) token.Position) (searchLoop, []specification, error) {
	fail := func(p token.Pos, msg string) (searchLoop, []specification, error) {
		return searchLoop{}, nil, unsupported(pos(p), "%s", msg)
	}
	loop, ok := stmt.(*ast.ForStmt)
	if !ok {
		return fail(stmt.Pos(), "search requires an ordinary for loop")
	}
	site := pos(loop.For)
	ann := specs.loops[site.Offset]
	if len(ann) == 0 || ann[0].kind != "invariant" {
		return fail(loop.For, "search requires an explicit index bounds invariant")
	}
	init, ok := loop.Init.(*ast.AssignStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
		return fail(loop.For, "search loop requires a fresh local index")
	}
	id, ok := init.Lhs[0].(*ast.Ident)
	n, nok := initializerIntLiteral(init.Rhs[0])
	if !ok || !validQuantName(id.Name) || id.Name == array || !nok || n != 0 {
		return fail(init.Pos(), "search loop index must start at zero")
	}
	guard, ok := ast.Unparen(loop.Cond).(*ast.BinaryExpr)
	post, pok := loop.Post.(*ast.IncDecStmt)
	if !ok || guard.Op != token.LSS || !initName(guard.X, id.Name) || !searchExtent(guard.Y, array) || !pok || post.Tok != token.INC || !initName(post.X, id.Name) {
		return fail(loop.For, "search loop needs index < extent(array) and a unit increment")
	}
	x := ast.Unparen(guard.Y).(*ast.CallExpr).Fun.(*ast.Ident)
	if info.Uses[x] != types.Universe.Lookup(x.Name) {
		return fail(x.Pos(), "search bound must resolve to builtin len or cap")
	}
	expr, err := parser.ParseExpr(ann[0].arg)
	if err != nil || !searchRange(expr, id.Name, array, true, true) {
		return searchLoop{}, nil, unsupported(ann[0].pos, "expected exact index bounds invariant")
	}
	delete(specs.loops, site.Offset)
	return searchLoop{id.Name, loop, ann[0].pos}, ann, nil
}

func checkSearchBreak(stmt ast.Stmt, array, index, flag string, info *types.Info, pos func(token.Pos) token.Position) (searchBreak, error) {
	fail := func(p token.Pos, msg string) (searchBreak, error) {
		return searchBreak{}, unsupported(pos(p), "%s", msg)
	}
	x, ok := stmt.(*ast.IfStmt)
	if !ok || x.Init != nil || x.Else != nil || len(x.Body.List) < 1 || len(x.Body.List) > 2 {
		return fail(stmt.Pos(), "search branches must be simple equality tests ending in break")
	}
	eq, ok := ast.Unparen(x.Cond).(*ast.BinaryExpr)
	if !ok || eq.Op != token.EQL || !searchIndex(eq.X, array, index) {
		return fail(x.Cond.Pos(), "search branch must test the current cell")
	}
	n, ok := initializerIntLiteral(eq.Y)
	if !ok {
		return fail(eq.Y.Pos(), "search comparison requires a fixed integer value")
	}
	b, ok := x.Body.List[len(x.Body.List)-1].(*ast.BranchStmt)
	if !ok || b.Tok != token.BREAK || b.Label != nil {
		return fail(x.Pos(), "search branch requires an unlabeled break")
	}
	out := searchBreak{match: n, position: pos(b.Pos())}
	if len(x.Body.List) == 2 {
		s, ok := x.Body.List[0].(*ast.AssignStmt)
		if !ok || s.Tok != token.ASSIGN || len(s.Lhs) != 1 || len(s.Rhs) != 1 || !initName(s.Lhs[0], flag) {
			return fail(x.Body.List[0].Pos(), "search branch can only set its flag before exit")
		}
		v, ok := searchBool(s.Rhs[0], info)
		if !ok {
			return fail(s.Rhs[0].Pos(), "search flag assignment must be literal Boolean")
		}
		out.assign = truth(v)
	}
	return out, nil
}

func searchRange(e ast.Expr, index, upper string, extent, inclusive bool) bool {
	if !extent {
		return initializerRange(e, index, upper, false, inclusive)
	}
	both, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if !ok || both.Op != token.LAND {
		return false
	}
	lo, ok := ast.Unparen(both.X).(*ast.BinaryExpr)
	if !ok || lo.Op != token.LEQ || !initName(lo.Y, index) {
		return false
	}
	zero, ok := initializerIntLiteral(lo.X)
	if !ok || zero != 0 {
		return false
	}
	hi, ok := ast.Unparen(both.Y).(*ast.BinaryExpr)
	op := token.LSS
	if inclusive {
		op = token.LEQ
	}
	return ok && hi.Op == op && initName(hi.X, index) && searchExtent(hi.Y, upper)
}

func parseSearchExistence(q specification, flag, array, index string, full bool) (int64, error) {
	fail := func(msg string) (int64, error) { return 0, unsupported(q.pos, "%s", msg) }
	if (!full && q.kind != "invariant") || (full && q.kind != "assert") {
		return fail("expected existential prefix invariant or final assertion")
	}
	left, text, err := searchAssertionParts(q)
	if err != nil {
		return 0, err
	}
	if left != flag {
		return fail("existential assertion must describe the declared flag")
	}
	sig, body, ok := strings.Cut(text, "::")
	args := strings.Fields(sig)
	if !ok || len(args) != 3 || args[0] != "exists" || !validQuantName(args[1]) || args[1] == array || args[1] == flag || (!full && args[1] == index) || args[2] != "int" {
		return fail("expected one unshadowed existential integer binder")
	}
	binder := args[1]
	body = strings.TrimSpace(body)
	if strings.HasPrefix(body, "{") {
		trigger, tail, closed := strings.Cut(body[1:], "}")
		expr, err := parser.ParseExpr(trigger)
		if !closed || err != nil || !searchIndex(expr, array, binder) {
			return fail("search trigger must be the bound array cell")
		}
		body = strings.TrimSpace(tail)
	}
	e, err := parser.ParseExpr(body)
	if err != nil {
		return fail("invalid existential search expression")
	}
	both, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if full {
		index = array
	}
	if !ok || both.Op != token.LAND || !searchRange(both.X, binder, index, full, false) {
		return fail("search existential requires exactly the prefix or whole-array bounds")
	}
	eq, ok := ast.Unparen(both.Y).(*ast.BinaryExpr)
	if !ok || eq.Op != token.EQL || !searchIndex(eq.X, array, binder) {
		return fail("expected an equality on the quantified cell")
	}
	value, ok := initializerIntLiteral(eq.Y)
	if !ok {
		return fail("search predicate requires one fixed integer needle")
	}
	return value, nil
}
