package front

import (
	"go/ast"
	"go/token"
	"slices"
)

var feAssigns = map[string]token.Token{
	"=": token.ASSIGN, ":=": token.DEFINE, "+=": token.ADD_ASSIGN, "-=": token.SUB_ASSIGN, "*=": token.MUL_ASSIGN, "/=": token.QUO_ASSIGN,
	"%=": token.REM_ASSIGN, "&=": token.AND_ASSIGN, "|=": token.OR_ASSIGN, "^=": token.XOR_ASSIGN, "<<=": token.SHL_ASSIGN,
	">>=": token.SHR_ASSIGN, "&^=": token.AND_NOT_ASSIGN,
}

// statements reads up to one of the closing tokens, which it leaves.
func (p *feParser) statements(closing ...string) (out []ast.Stmt) {
	for {
		for p.got(";") {
		}
		if p.is(closing...) {
			return out
		}
		out = append(out, p.statement())
		p.separator()
	}
}

func (p *feParser) block() *ast.BlockStmt {
	b := &ast.BlockStmt{Lbrace: p.want("{")}
	old, bare := p.level, p.bare
	p.level, p.bare = 0, false
	b.List = p.statements("}")
	p.level, p.bare = old, bare
	b.Rbrace = p.want("}")
	return b
}

func (p *feParser) stmt(at token.Pos, op string, args []ast.Expr, body []ast.Stmt) *feStmt {
	return &feStmt{BadStmt: ast.BadStmt{From: at, To: p.last()}, Op: op, Args: args, Body: body}
}

func (p *feParser) statement() ast.Stmt {
	defer p.deeper()()
	at := p.pos()
	k := p.tok().kind
	one := func(op string) ast.Stmt {
		p.next()
		e := p.expr()
		return p.stmt(at, op, []ast.Expr{e}, nil)
	}
	switch k {
	case "{":
		return p.block()
	case "const", "type":
		return &ast.DeclStmt{Decl: p.declaration()}
	case "var":
		d := p.declaration()
		if !p.is(":|") {
			return &ast.DeclStmt{Decl: d}
		}
		v := d.Specs[len(d.Specs)-1].(*ast.ValueSpec)
		if !d.Lparen.IsValid() && len(v.Names) > 1 {
			p.reject("expected one variable before :|")
		}
		if d.Lparen.IsValid() || len(v.Names) != 1 || v.Type == nil || v.Values != nil || p.f.shared[v.Names[0]] {
			p.refuse("expected one variable with a type before :|")
		}
		p.next()
		cond := p.expr()
		return p.stmt(at, ":|", []ast.Expr{v.Names[0], v.Type, cond}, nil)
	case "ghost":
		if p.peekIs(1, "struct", "[") {
			break // an expression that starts with a ghost type
		}
		p.next()
		s := p.statement()
		return p.stmt(at, k, nil, []ast.Stmt{s})
	case "fold", "unfold", "assume", "refute", "inhale", "exhale", "apply":
		return one(k)
	case "assert":
		s := one(k).(*feStmt)
		if p.got("by") {
			s.Op = "assert by"
			if p.got("contra") {
				s.Op = "assert by contra"
			}
			s.Body = []ast.Stmt{p.block()}
			s.To = p.last()
		}
		return s
	case "openDupPkgInv":
		p.next()
		return p.stmt(at, k, nil, nil)
	case "package":
		p.next()
		var wand ast.Expr
		p.control(func() { wand = p.expr() })
		var body []ast.Stmt
		if p.is("{") {
			body = []ast.Stmt{p.block()}
		}
		return p.stmt(at, k, []ast.Expr{wand}, body)
	case "critical":
		p.next()
		p.bare = true
		inv := p.expr()
		p.bare = false
		return p.stmt(at, k, []ast.Expr{inv}, p.round())
	case "proof":
		p.next()
		var fn ast.Expr
		p.inside(func() { fn = p.binary(feBinaries["implements"].prec + 1) }) // the block comes later
		p.want("implements")
		use := p.specUse(p.twoBraces())
		b := p.block()
		s := p.stmt(at, k, []ast.Expr{fn}, []ast.Stmt{b})
		s.Extra = use
		return s
	case "match":
		p.next()
		var on ast.Expr
		p.control(func() { on = p.expr() })
		p.want("{")
		var clauses []feMatchClause
		for !p.is("}") {
			c := p.matchCase()
			c.body = p.statements("case", "default", "}")
			clauses = append(clauses, c)
		}
		p.want("}")
		s := p.stmt(at, k, []ast.Expr{on}, nil)
		s.Extra = clauses
		return s
	case "go", "defer":
		p.next()
		if k == "defer" && p.is("fold", "unfold") {
			s := p.statement()
			return p.stmt(at, k, nil, []ast.Stmt{s})
		}
		e := p.expr()
		c, ok := feUnparen(e).(*ast.CallExpr)
		switch {
		case !ok:
			return p.stmt(at, k, []ast.Expr{e}, nil)
		case k == "go":
			return &ast.GoStmt{Go: at, Call: c}
		}
		return &ast.DeferStmt{Defer: at, Call: c}
	case "return":
		p.next()
		s := &ast.ReturnStmt{Return: at}
		if !p.is(";", "}", ")") {
			s.Results = p.exprs()
		}
		return s
	case "break", "continue", "goto", "fallthrough":
		p.next()
		s := &ast.BranchStmt{TokPos: at, Tok: map[string]token.Token{"break": token.BREAK, "continue": token.CONTINUE, "goto": token.GOTO, "fallthrough": token.FALLTHROUGH}[k]}
		if k == "goto" || k != "fallthrough" && p.is("name") {
			s.Label = p.name()
		}
		return s
	case "if":
		return p.ifs()
	case "switch":
		return p.switches()
	case "select":
		return p.selects()
	case "for":
		return p.loop(&feSpec{pos: at})
	case "outline", "requires", "ensures", "preserves", "invariant", "decreases", "pure", "trusted", "opaque", "mayInit", "opensInvariants", "atomic", "#backend":
		spec := p.specification()
		if p.is("for") {
			for _, c := range spec.clauses {
				if c.kind != "invariant" {
					p.refuse("a loop cannot have %s", c.kind)
				}
			}
			loop := feSpec{pos: spec.pos, clauses: spec.clauses, measures: spec.measures}
			if len(spec.measures) > 1 || spec.pure || spec.trusted || spec.opaque || spec.mayInit || spec.opensInv || spec.atomic || spec.backend {
				p.refuse("this specification does not belong to a loop")
			}
			return p.loop(&loop)
		}
		p.noInvariant(spec)
		p.want("outline")
		s := p.stmt(at, "outline", nil, p.round())
		s.To = p.last()
		p.f.specs[s] = spec
		return s
	case "name":
		if p.peekIs(1, ":") {
			s := &ast.LabeledStmt{Label: p.name(), Colon: p.want(":")}
			if p.is(";", "}", ")", "case", "default") {
				s.Stmt = &ast.EmptyStmt{Semicolon: p.pos(), Implicit: true}
			} else {
				s.Stmt = p.statement()
			}
			return s
		}
	}
	return p.simple()
}

// round is a list of statements in parentheses.
func (p *feParser) round() []ast.Stmt {
	p.want("(")
	old := p.level
	p.level = 0
	out := p.statements(")")
	p.level = old
	p.want(")")
	return out
}

// beforeBlock reports whether the rest of a loop's head has no separator, so that
// x = range(e) is a range over (e) and not an init statement.
func (p *feParser) beforeBlock() bool {
	depth := 0
	for _, t := range p.ts[p.i:] {
		switch t.kind {
		case "(", "[":
			depth++
		case ")", "]":
			depth--
		case "{":
			if depth == 0 {
				return true
			}
		case ";", "":
			if depth <= 0 {
				return false
			}
		}
	}
	return false
}

// twoBraces reports whether the braces after the coming name are followed by
// others: name{params} { .. }.
func (p *feParser) twoBraces() bool {
	depth := 0
	for i := p.i; i < len(p.ts); i++ {
		switch p.ts[i].kind {
		case "{":
			depth++
		case "}":
			if depth--; depth == 0 {
				return i+1 < len(p.ts) && p.ts[i+1].kind == "{"
			}
		case ";":
			if depth == 0 {
				return false
			}
		}
	}
	return false
}

// simple is an expression, a send, an assignment, a declaration with := or an
// increment. In a for clause, the right side may be a range, see loop.
func (p *feParser) simple() ast.Stmt {
	ats := p.ats
	left := p.exprs()
	k := p.tok().kind
	at := p.pos()
	if tok, ok := feAssigns[k]; ok {
		if tok == token.DEFINE {
			for _, e := range left {
				if _, ok := e.(*ast.Ident); !ok {
					p.refuse("expected names before :=")
				}
			}
			p.ats = ats
		}
		p.next()
		s := &ast.AssignStmt{Lhs: left, TokPos: at, Tok: tok}
		if p.is("range") && (!p.peekIs(1, "(") || p.beforeBlock()) && p.level < 0 && (tok == token.ASSIGN || tok == token.DEFINE) {
			return s
		}
		s.Rhs = p.exprs()
		if tok != token.ASSIGN && tok != token.DEFINE && (len(left) != 1 || len(s.Rhs) != 1) {
			p.refuse("an assignment with an operator has one variable and one value")
		}
		return s
	}
	if len(left) != 1 {
		p.refuse("expected an assignment")
	}
	switch k {
	case "++", "--":
		p.next()
		return &ast.IncDecStmt{X: left[0], TokPos: at, Tok: map[string]token.Token{"++": token.INC, "--": token.DEC}[k]}
	case "<-":
		p.next()
		return &ast.SendStmt{Chan: left[0], Arrow: at, Value: p.expr()}
	}
	return &ast.ExprStmt{X: left[0]}
}

// condition gives the expression of a control clause.
func (p *feParser) condition(s ast.Stmt) ast.Expr {
	if s == nil {
		return nil
	}
	x, ok := s.(*ast.ExprStmt)
	if !ok {
		p.refuse("expected a condition")
	}
	return x.X
}

func (p *feParser) ifs() ast.Stmt {
	s := &ast.IfStmt{If: p.want("if")}
	p.control(func() {
		var first ast.Stmt
		if !p.is(";") {
			first = p.simple()
		}
		if p.got(";") {
			s.Init = first
			s.Cond = p.expr()
		} else {
			s.Cond = p.condition(first)
		}
	})
	s.Body = p.block()
	if p.got("else") {
		if p.is("if") {
			s.Else = p.ifs()
		} else {
			s.Else = p.block()
		}
	}
	return s
}

func (p *feParser) switches() ast.Stmt {
	at := p.want("switch")
	var init, tag ast.Stmt
	p.control(func() {
		if !p.is(";", "{") {
			tag = p.simple()
		}
		if p.got(";") {
			init, tag = tag, nil
			if !p.is("{") {
				tag = p.simple()
			}
		}
	})
	types := false
	switch x := tag.(type) {
	case *ast.ExprStmt:
		t, ok := x.X.(*ast.TypeAssertExpr)
		types = ok && t.Type == nil
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			t, ok := x.Rhs[0].(*ast.TypeAssertExpr)
			types = ok && t.Type == nil
		}
	}
	body := &ast.BlockStmt{Lbrace: p.want("{")}
	old := p.level
	p.level = 0
	for !p.is("}") {
		c := &ast.CaseClause{Case: p.pos()}
		if !p.got("default") {
			p.want("case")
			c.List = p.exprs()
		}
		c.Colon = p.want(":")
		c.Body = p.statements("case", "default", "}")
		body.List = append(body.List, c)
	}
	p.level = old
	body.Rbrace = p.want("}")
	if types {
		return &ast.TypeSwitchStmt{Switch: at, Init: init, Assign: tag, Body: body}
	}
	return &ast.SwitchStmt{Switch: at, Init: init, Tag: p.condition(tag), Body: body}
}

func (p *feParser) selects() ast.Stmt {
	s := &ast.SelectStmt{Select: p.want("select")}
	s.Body = &ast.BlockStmt{Lbrace: p.want("{")}
	old := p.level
	p.level = 0
	for !p.is("}") {
		c := &ast.CommClause{Case: p.pos()}
		if !p.got("default") {
			p.want("case")
			c.Comm = p.simple()
		}
		c.Colon = p.want(":")
		c.Body = p.statements("case", "default", "}")
		s.Body.List = append(s.Body.List, c)
	}
	p.level = old
	s.Body.Rbrace = p.want("}")
	return s
}

func (p *feParser) loop(spec *feSpec) ast.Stmt {
	at := p.want("for")
	var init, post ast.Stmt
	var cond ast.Expr
	var over *ast.RangeStmt
	var with *ast.Ident
	ranged := func(a *ast.AssignStmt) {
		over = &ast.RangeStmt{For: at, Range: p.want("range")}
		if a != nil {
			over.Key, over.Tok, over.TokPos = a.Lhs[0], a.Tok, a.TokPos
			if len(a.Lhs) > 1 {
				over.Value = a.Lhs[1]
			}
			if len(a.Lhs) > 2 { // a type error, which the rule for range reports
				p.f.more[over] = a.Lhs[2:]
			}
		}
		over.X = p.expr()
		if p.got("with") && p.is("name") {
			with = p.name()
		}
	}
	p.control(func() {
		if p.is("{") {
			return
		}
		if p.is("range") && !p.peekIs(1, "(") {
			ranged(nil)
			return
		}
		var first ast.Stmt
		if !p.is(";") {
			first = p.simple()
			if a, ok := first.(*ast.AssignStmt); ok && a.Rhs == nil {
				ranged(a)
				return
			}
		}
		if !p.got(";") {
			cond = p.condition(first)
			return
		}
		init = first
		if !p.is(";") {
			cond = p.expr()
		}
		p.want(";")
		if !p.is("{") {
			post = p.simple()
		}
	})
	body := p.block()
	if over != nil {
		over.Body = body
		p.f.specs[over] = spec
		if with != nil {
			p.f.with[over] = with
		}
		return over
	}
	s := &ast.ForStmt{For: at, Init: init, Cond: cond, Post: post, Body: body}
	p.f.specs[s] = spec
	return s
}

// feChildren calls visit for each child of n in source order. known is false for
// a node that this package has never heard of: the caller must refuse the file.
func feChildren(n ast.Node, visit func(ast.Node)) (known bool) {
	expr := func(es ...ast.Expr) {
		for _, e := range es {
			if e != nil {
				visit(e)
			}
		}
	}
	stmt := func(ss ...ast.Stmt) {
		for _, s := range ss {
			if s != nil {
				visit(s)
			}
		}
	}
	idents := func(ids []*ast.Ident) {
		for _, id := range ids {
			visit(id)
		}
	}
	fields := func(fs []*ast.Field) {
		for _, f := range fs {
			visit(f)
		}
	}
	list := func(l *ast.FieldList) {
		if l != nil {
			fields(l.List)
		}
	}
	block := func(b *ast.BlockStmt) {
		if b != nil {
			visit(b)
		}
	}
	clauses := func(cs []feMatchClause) {
		for _, c := range cs {
			expr(c.pattern, c.value)
			stmt(c.body...)
		}
	}
	use := func(u *feSpecUse) {
		expr(u.fn)
		expr(u.params...)
	}
	switch x := n.(type) {
	case *ast.Ident, *ast.BasicLit, *ast.EmptyStmt, *ast.ImportSpec:
	case *ast.File:
		for _, d := range x.Decls {
			visit(d)
		}
	case *ast.GenDecl:
		for _, s := range x.Specs {
			visit(s)
		}
	case *ast.ValueSpec:
		idents(x.Names)
		expr(x.Type)
		expr(x.Values...)
	case *ast.TypeSpec:
		visit(x.Name)
		expr(x.Type)
	case *ast.FuncDecl:
		list(x.Recv)
		visit(x.Name)
		visit(x.Type)
		block(x.Body)
	case *feMember:
		expr(x.Types...)
		list(x.Recv)
		if x.Name != nil {
			visit(x.Name)
		}
		list(x.Args)
		expr(x.Body)
		for _, a := range x.Aliases {
			visit(a.name)
			visit(a.value)
		}
		switch methods := x.Extra.(type) {
		case nil:
		case []*ast.FuncDecl:
			for _, m := range methods {
				visit(m)
			}
		default:
			return false
		}
	case *ast.Field:
		idents(x.Names)
		expr(x.Type)
	case *ast.ParenExpr:
		expr(x.X)
	case *ast.SelectorExpr:
		expr(x.X)
		visit(x.Sel)
	case *ast.IndexExpr:
		expr(x.X, x.Index)
	case *ast.SliceExpr:
		expr(x.X, x.Low, x.High, x.Max)
	case *ast.TypeAssertExpr:
		expr(x.X, x.Type)
	case *ast.CallExpr:
		expr(x.Fun)
		expr(x.Args...)
	case *ast.StarExpr:
		expr(x.X)
	case *ast.UnaryExpr:
		expr(x.X)
	case *ast.BinaryExpr:
		expr(x.X, x.Y)
	case *ast.KeyValueExpr:
		expr(x.Key, x.Value)
	case *ast.CompositeLit:
		expr(x.Type)
		expr(x.Elts...)
	case *ast.Ellipsis:
		expr(x.Elt)
	case *ast.ArrayType:
		expr(x.Len, x.Elt)
	case *ast.MapType:
		expr(x.Key, x.Value)
	case *ast.ChanType:
		expr(x.Value)
	case *ast.StructType:
		list(x.Fields)
	case *ast.InterfaceType:
		list(x.Methods)
	case *ast.FuncType:
		list(x.Params)
		list(x.Results)
	case *feForm:
		fields(x.Vars)
		switch extra := x.Extra.(type) {
		case nil:
		case []*ast.Ident:
			idents(extra)
		case *ast.Ident: // the label of old
		case [][]ast.Expr:
			for _, t := range extra {
				expr(t...)
			}
		case []feMatchClause:
			defer clauses(extra)
		case *feSpecUse:
			defer use(extra)
		case *feClosure:
			if extra.name != nil {
				visit(extra.name)
			}
			visit(extra.typ)
			block(extra.body)
		case []feAdtClause:
			for _, c := range extra {
				visit(c.name)
				fields(c.fields)
			}
		case []feDomainClause:
			for _, c := range extra {
				if c.name != nil {
					visit(c.name)
					visit(c.typ)
				}
				expr(c.axiom)
			}
		default:
			return false
		}
		expr(x.Type)
		expr(x.Args...)
	case *feStmt:
		expr(x.Args...)
		switch extra := x.Extra.(type) {
		case nil:
		case []feMatchClause:
			clauses(extra)
		case *feSpecUse:
			use(extra)
		default:
			return false
		}
		stmt(x.Body...)
	case *ast.BlockStmt:
		stmt(x.List...)
	case *ast.DeclStmt:
		visit(x.Decl)
	case *ast.ExprStmt:
		expr(x.X)
	case *ast.SendStmt:
		expr(x.Chan, x.Value)
	case *ast.IncDecStmt:
		expr(x.X)
	case *ast.AssignStmt:
		expr(x.Lhs...)
		expr(x.Rhs...)
	case *ast.GoStmt:
		visit(x.Call)
	case *ast.DeferStmt:
		visit(x.Call)
	case *ast.ReturnStmt:
		expr(x.Results...)
	case *ast.BranchStmt: // a label is not an expression
	case *ast.LabeledStmt:
		stmt(x.Stmt)
	case *ast.IfStmt:
		stmt(x.Init)
		expr(x.Cond)
		block(x.Body)
		stmt(x.Else)
	case *ast.CaseClause:
		expr(x.List...)
		stmt(x.Body...)
	case *ast.SwitchStmt:
		stmt(x.Init)
		expr(x.Tag)
		block(x.Body)
	case *ast.TypeSwitchStmt:
		stmt(x.Init, x.Assign)
		block(x.Body)
	case *ast.CommClause:
		stmt(x.Comm)
		stmt(x.Body...)
	case *ast.SelectStmt:
		block(x.Body)
	case *ast.ForStmt:
		stmt(x.Init)
		expr(x.Cond)
		stmt(x.Post)
		block(x.Body)
	case *ast.RangeStmt:
		expr(x.Key, x.Value, x.X)
		block(x.Body)
	default:
		return false
	}
	return true
}

// feWalk visits n, its clauses and all its children, before what follows them.
// It stops below a node for which visit returns false. The result is the first
// node that has no place here, or nil. ast.Inspect cannot read the new nodes.
func (f *feFile) feWalk(n ast.Node, visit func(ast.Node) bool) (unknown ast.Node) {
	if !visit(n) {
		return nil
	}
	below := func(c ast.Node) {
		if u := f.feWalk(c, visit); u != nil && unknown == nil {
			unknown = u
		}
	}
	if over, ok := n.(*ast.RangeStmt); ok {
		for _, e := range f.more[over] {
			below(e)
		}
	}
	if s := f.specs[n]; s != nil {
		for _, c := range s.clauses {
			below(c.expr)
		}
		for _, m := range s.measures {
			for _, e := range slices.Concat(m.tuple, []ast.Expr{m.cond}) {
				if e != nil {
					below(e)
				}
			}
		}
	}
	if !feChildren(n, below) && unknown == nil {
		return n
	}
	return unknown
}
