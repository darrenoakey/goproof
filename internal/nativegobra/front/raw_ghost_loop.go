package front

import (
	"go/ast"
	"go/token"
	"go/types"
	"sort"
	"strings"
)

// Raw ghost loop mode is a deliberately narrow slice of Gobra's default,
// unchecked integer semantics. Pinned Gobra v26.09 encodes `int` as Viper's
// mathematical Int when --overflow is absent; such a function is lowered
// with exact (unbounded) arithmetic and proved only by the exact linear
// backend. There is no Go overflow guarantee in this mode.
//
// Accepted shape: a package of ordinary functions with int/bool parameters
// and no results or contracts; statements are `ghost var x T [= e]`, local
// var declarations, assignments (=, :=, +=, -=, *=), ++/--, if/else, empty
// returns and three-clause or condition-only for loops. A for statement may
// be directly preceded by standalone `invariant e` lines; they are proved by
// the shared scalar induction/cut principle in loop.go. Ghost locals may be
// read only in invariants; any executable use (read or write) is refused, so
// ghost state cannot reach executable guards or state. Everything else is
// explicitly unsupported.
type rawGhostLoopScan struct {
	active     bool
	decls      map[int]token.Position  // offset of `var` -> `ghost` keyword
	invariants map[int][]specification // offset of `for` -> clauses
	pending    []specification         // clauses awaiting their `for`
	first      token.Position          // first ghost-mode keyword
}

// rawGhostLoopKeyword selects this mode only for `invariant` or a `ghost var`
// declaration; other ghost forms (ghost functions, ghost `integer`) keep their
// existing refusal so independent lanes can own them.
func rawGhostLoopKeyword(ts []rawToken, i int) bool {
	t := ts[i]
	if t.tok != token.IDENT {
		return false
	}
	return t.lit == "invariant" || t.lit == "ghost" && i+1 < len(ts) && ts[i+1].tok == token.VAR
}

// rawGhostLoopToken handles ghost-mode tokens at ts[i]. It returns the index of
// the last consumed token and whether the token was handled.
func rawGhostLoopToken(ts []rawToken, i int, src, body []byte, depth int, g *rawGhostLoopScan) (int, bool, error) {
	t := ts[i]
	if !g.active {
		return i, false, nil
	}
	isInvariant := t.tok == token.IDENT && t.lit == "invariant"
	if len(g.pending) > 0 && t.tok != token.SEMICOLON && t.tok != token.FOR && !isInvariant {
		return i, false, unsupported(g.pending[0].pos, "raw loop invariant must directly precede a for statement")
	}
	statementStart := depth >= 1 && i > 0 && (ts[i-1].tok == token.SEMICOLON || ts[i-1].tok == token.LBRACE)
	switch {
	case t.tok == token.FOR:
		if len(g.pending) > 0 {
			g.invariants[t.pos.Offset] = g.pending
			g.pending = nil
		}
		return i, false, nil
	case t.tok == token.IDENT && t.lit == "ghost":
		if !statementStart || i+1 >= len(ts) || ts[i+1].tok != token.VAR || ts[i+1].pos.Line != t.pos.Line {
			return i, false, unsupported(t.pos, "raw ghost is supported only as a local `ghost var` declaration")
		}
		g.decls[ts[i+1].pos.Offset] = t.pos
		copy(body[t.pos.Offset:t.pos.Offset+len(t.lit)], "     ")
		return i, true, nil
	case t.tok == token.IDENT && t.lit == "invariant":
		if !statementStart {
			return i, false, unsupported(t.pos, "misplaced raw loop invariant")
		}
		start := t.pos.Offset + len(t.lit)
		end := start
		j := i + 1
		for ; ts[j].tok != token.SEMICOLON && ts[j].tok != token.RBRACE && ts[j].tok != token.EOF; j++ {
			x := ts[j]
			if x.pos.Line != t.pos.Line || !gobraTermToken(x, true, false) || (x.tok == token.IDENT && x.lit == "old") {
				return i, false, unsupported(x.pos, "unsupported token in raw invariant clause")
			}
			end = x.pos.Offset + len(x.tok.String())
			if x.tok == token.IDENT || x.tok == token.INT {
				end = x.pos.Offset + len(x.lit)
			}
		}
		if end == start {
			return i, false, unsupported(t.pos, "invariant requires a Boolean expression")
		}
		if ts[j].tok != token.SEMICOLON || ts[j].lit != "\n" {
			return i, false, unsupported(t.pos, "raw loop invariant must occupy its own line")
		}
		g.pending = append(g.pending, specification{"invariant", strings.TrimSpace(string(src[start:end])), t.pos})
		for k := t.pos.Offset; k < end; k++ {
			body[k] = ' '
		}
		return j - 1, true, nil
	}
	return i, false, nil
}

// rawGhostLoopExecutableToken admits the executable integer loop syntax.
func rawGhostLoopExecutableToken(t rawToken) bool {
	switch t.tok {
	case token.VAR, token.FOR, token.INC, token.DEC, token.LBRACE, token.RBRACE:
		return true
	case token.QUO, token.REM, token.QUO_ASSIGN, token.REM_ASSIGN:
		return false // Go truncating division is not modeled mathematically here.
	}
	return gobraIntToken(t)
}

func loadRawGhostLoop(fset *token.FileSet, file *ast.File, specs map[int][]specification, assertions map[int]specification, mode *rawScanMode, options RawOptions, width int) (*Program, error) {
	g := &mode.ghostLoop
	if options.Overflow {
		return nil, unsupported(g.first, "raw ghost loop mode supports only Gobra's default unchecked integers")
	}
	if mode.heap || mode.opaque {
		return nil, unsupported(g.first, "raw ghost loop mode cannot be combined with heap or uninterpreted integer syntax")
	}
	if len(specs) != 0 || len(assertions) != 0 {
		return nil, unsupported(g.first, "contracts and assertions are unsupported in raw ghost loop mode")
	}
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	ghostDecls := make(map[*ast.ValueSpec]bool)
	loopSpecs := make(map[*ast.ForStmt][]specification)
	var annotated []*ast.ForStmt // source order, for deterministic diagnostics
	var invalid error
	fail := func(n ast.Node, format string, args ...any) {
		if invalid == nil {
			invalid = unsupported(pos(n.Pos()), format, args...)
		}
	}
	typeName := func(e ast.Expr) bool {
		id, ok := e.(*ast.Ident)
		return ok && (id.Name == "int" || id.Name == "bool")
	}
	name := func(id *ast.Ident) {
		if id.Name == "_" || id.Name == "true" || id.Name == "false" || gobraScalarType(id.Name, true) {
			fail(id, "reserved name in raw ghost loop code")
		}
	}
	if file.Name.Name == "true" || file.Name.Name == "false" || gobraScalarType(file.Name.Name, true) {
		fail(file.Name, "reserved name in raw ghost loop code")
	}
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil || fn.Recv != nil || fn.Type.TypeParams != nil || fn.Name.Name == "init" {
			fail(decl, "raw ghost loop mode requires a package of ordinary body-bearing functions")
			break
		}
		name(fn.Name)
		if fn.Type.Results != nil && len(fn.Type.Results.List) != 0 {
			fail(fn.Type.Results, "raw ghost loop functions have no results")
		}
		for _, field := range fn.Type.Params.List {
			if !typeName(field.Type) {
				fail(field, "raw ghost loop parameters must be int or bool")
			}
			for _, id := range field.Names {
				name(id)
			}
		}
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			if invalid != nil {
				return false
			}
			switch x := n.(type) {
			case nil, *ast.BlockStmt, *ast.Ident, *ast.ParenExpr:
			case *ast.DeclStmt:
				d, ok := x.Decl.(*ast.GenDecl)
				if !ok || d.Tok != token.VAR || d.Lparen.IsValid() || len(d.Specs) != 1 {
					fail(x, "raw ghost loop mode supports single local var declarations")
					return false
				}
				spec := d.Specs[0].(*ast.ValueSpec)
				if spec.Type == nil || !typeName(spec.Type) {
					fail(spec, "raw ghost loop locals require an explicit int or bool type")
				}
				for _, id := range spec.Names {
					name(id)
				}
				if _, ok := g.decls[pos(d.TokPos).Offset]; ok {
					ghostDecls[spec] = true
					delete(g.decls, pos(d.TokPos).Offset)
				}
				for _, v := range spec.Values {
					ast.Inspect(v, func(m ast.Node) bool { return invalid == nil && rawGhostLoopExpr(m, fail) })
				}
				return false
			case *ast.AssignStmt:
				switch x.Tok {
				case token.ASSIGN, token.DEFINE, token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN:
				default:
					fail(x, "unsupported raw ghost loop assignment %s", x.Tok)
				}
				for _, lhs := range x.Lhs {
					id, ok := lhs.(*ast.Ident)
					if !ok {
						fail(lhs, "raw ghost loop assignment requires a variable")
					} else {
						name(id)
					}
				}
				for _, v := range x.Rhs {
					ast.Inspect(v, func(m ast.Node) bool { return invalid == nil && rawGhostLoopExpr(m, fail) })
				}
				return false
			case *ast.IncDecStmt:
				if _, ok := x.X.(*ast.Ident); !ok {
					fail(x, "raw ghost loop increment requires a variable")
				}
			case *ast.IfStmt:
				if x.Init != nil {
					fail(x.Init, "raw Gobra if initializer is unsupported")
				}
			case *ast.ForStmt:
				if qs, ok := g.invariants[pos(x.For).Offset]; ok {
					loopSpecs[x] = qs
					annotated = append(annotated, x)
					delete(g.invariants, pos(x.For).Offset)
				}
			case *ast.ReturnStmt:
				if len(x.Results) != 0 {
					fail(x, "raw ghost loop functions have no results")
				}
			case *ast.ExprStmt:
				fail(x, "unsupported raw ghost loop expression statement")
			default:
				if !rawGhostLoopExpr(n, fail) {
					return false
				}
			}
			return invalid == nil
		})
		if invalid != nil {
			return nil, invalid
		}
	}
	if invalid != nil {
		return nil, invalid
	}
	if first := ghostLoopFirstPosition(g.decls); first.IsValid() {
		return nil, unsupported(first, "raw ghost declaration was not lowered")
	}
	for _, offset := range ghostLoopSortedKeys(g.invariants) {
		return nil, unsupported(g.invariants[offset][0].pos, "raw loop invariant was not attached to a for statement")
	}

	// go/types must see locals read only by invariants. Temporarily add a
	// read marker at the top of each annotated loop body (where the loop
	// variables and enclosing locals are in scope); it never reaches the
	// verifier, which re-checks every clause from its original text.
	type saved struct {
		body *ast.BlockStmt
		list []ast.Stmt
	}
	var restore []saved
	undo := func() {
		for _, r := range restore {
			r.body.List = r.list
		}
	}
	for _, f := range annotated {
		qs := loopSpecs[f]
		restore = append(restore, saved{f.Body, f.Body.List})
		var markers []ast.Stmt
		for _, q := range qs {
			text, err := goContract(q.arg)
			if err != nil {
				undo()
				return nil, unsupported(q.pos, "%v", err)
			}
			q.arg = text
			m, err := opaqueAssertMarker(q, f.Body.Lbrace)
			if err != nil {
				undo()
				return nil, err
			}
			markers = append(markers, m)
		}
		f.Body.List = append(markers, f.Body.List...)
	}
	info := typeInfo()
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", "amd64")}
	pkg, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	undo()
	if err != nil {
		return nil, err
	}

	// Ghost isolation: after removing the markers, no executable syntax may
	// mention a ghost local, so no executable guard, value or frame can
	// depend on ghost state. Ghost initializers may read executable values.
	ghosts := make(map[types.Object]bool)
	for spec := range ghostDecls {
		for _, id := range spec.Names {
			ghosts[info.Defs[id]] = true
		}
	}
	ast.Inspect(file, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && invalid == nil && ghosts[info.Uses[id]] {
			fail(id, "ghost variable %q used in executable code", id.Name)
		}
		return invalid == nil
	})
	if invalid != nil {
		return nil, invalid
	}

	loops := make(map[*ast.ForStmt]loopSpec, len(loopSpecs))
	for _, f := range annotated {
		var spec loopSpec
		for _, q := range loopSpecs[f] {
			c, err := parseClause(fset, pkg, f.Body.Lbrace, q.pos, q.arg, nil)
			if err != nil {
				return nil, err
			}
			if err := cutFree(c); err != nil {
				return nil, err
			}
			spec.invariants = append(spec.invariants, c)
		}
		loops[f] = spec
	}
	calls := newCallCatalog(fset, pkg)
	for _, decl := range file.Decls {
		calls.add(info, decl.(*ast.FuncDecl), &rawFunctionSpec{mathematical: true})
	}
	p := &Program{Package: pkg.Name(), Files: []string{pos(file.Pos()).Filename}}
	for _, decl := range file.Decls {
		f, err := lowerFunction(calls, info, decl.(*ast.FuncDecl), nil, loops, width)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	if len(p.Functions) == 0 {
		return nil, unsupported(pos(file.Pos()), "raw ghost loop package has no functions")
	}
	if err := p.validateCallDAG(); err != nil {
		return nil, err
	}
	return p, nil
}

// rawGhostLoopExpr admits integer/Boolean operators with exact linear meaning.
func rawGhostLoopExpr(n ast.Node, fail func(ast.Node, string, ...any)) bool {
	switch x := n.(type) {
	case nil, *ast.Ident, *ast.ParenExpr:
	case *ast.BasicLit:
		if !gobraIntToken(rawToken{tok: x.Kind, lit: x.Value}) || x.Kind != token.INT {
			fail(x, "unsupported raw literal")
		}
	case *ast.UnaryExpr:
		if x.Op != token.SUB && x.Op != token.NOT && x.Op != token.ADD {
			fail(x, "unsupported raw ghost loop operator %s", x.Op)
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.ADD, token.SUB, token.MUL, token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ, token.LAND, token.LOR:
		default:
			fail(x, "unsupported raw ghost loop operator %s", x.Op)
		}
	default:
		fail(n, "unsupported raw ghost loop syntax %T", n)
	}
	return true
}

func ghostLoopFirstPosition(m map[int]token.Position) token.Position {
	if keys := ghostLoopSortedKeys(m); len(keys) != 0 {
		return m[keys[0]]
	}
	return token.Position{}
}

func ghostLoopSortedKeys[V any](m map[int]V) []int {
	keys := make([]int, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	return keys
}
