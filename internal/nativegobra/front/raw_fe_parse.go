package front

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/token"
	"slices"
)

// The parser follows GobraParser.g4 and GoParser.g4 of v26.09. A file it cannot
// read is refused. It never says that Gobra rejects the file.

const maxFeDepth = 400

type feParser struct {
	f   *feFile
	tf  *token.File
	ts  []feToken
	i   int
	ats int // names followed by @ that no declaration has taken yet
	// bare is set for the predicate of critical P ( .. ), which is not a call.
	bare        bool
	operandType bool // the type that is read stands where an expression can
	pattern     bool // ?x is allowed
	// doubt is set where this parser chose between two readings and Gobra's may have
	// taken the other, until the member ends. Nothing is called a syntax error then.
	doubt bool
	late  *feReject // found by Gobra after the whole file was read
	level int       // below zero in a control clause, where T { starts a block
	depth int
}

// feStop carries a refusal out of the parser.
type feStop struct{ err error }

// feReject is a syntax error of Gobra's. Only what no reading of its grammar allows is
// one; whatever else this parser cannot read is refused. There is one for a file.
type feReject struct {
	at      token.Pos
	message string
}

// parseError makes a syntax error of a rejection. A file with options is refused:
// they could change what is read.
func (f *feFile) parseError(x feReject) error {
	if f.options {
		return unsupported(f.at(x.at), "%s, in a file with options", x.message)
	}
	return &RawParseErrors{issues: []RawTypeDiagnostic{{Position: f.at(x.at), Message: x.message}}}
}

// parseGobra reads one file. The positions of all nodes belong to fset.
func parseGobra(fset *token.FileSet, name string, src []byte) (f *feFile, err error) {
	if len(src) > maxRawFile {
		return nil, fmt.Errorf("%s: native front: Gobra snapshot exceeds size limit", name)
	}
	tf := fset.AddFile(name, -1, len(src))
	tf.SetLinesForContent(src)
	ts, digit, err := feLex(tf, src)
	if err != nil {
		return nil, err
	}
	f = &feFile{
		name: name, fset: fset, specs: map[ast.Node]*feSpec{}, ghost: map[ast.Node]bool{},
		shared: map[*ast.Ident]bool{}, implicit: map[*ast.ValueSpec]*ast.ValueSpec{}, with: map[*ast.RangeStmt]*ast.Ident{}, more: map[*ast.RangeStmt][]ast.Expr{}, options: bytes.Contains(src, []byte("##(")),
	}
	// The options of the file are read here, for the first syntax error counts
	// above all. A hyper option changes what rel means and nothing else, so a file
	// whose every option is a hyper one is not a file with options: the shared
	// checker reads hyper and refuses nothing for it. A -I is read by the loader
	// (InFileIncludes) and makes the file one with options, as before; any other
	// option is a refusal.
	if f.options {
		f.options = false
		hyper, err := InFileOptions(name, src, func(string) { f.options = true })
		if err != nil {
			return nil, err
		}
		f.hyper = hyper
	}
	p := &feParser{f: f, tf: tf, ts: ts}
	number := p.numbers()
	if digit != nil && (number == nil || digit.at < number.at) {
		number = digit
	}
	defer func() {
		if r := recover(); r != nil {
			// The first syntax error counts. One at a number is certain even if this
			// parser cannot read what comes after it.
			first := p.pos()
			x, rejected := r.(feReject)
			if rejected {
				first = x.at
			}
			if _, stopped := r.(feStop); (rejected || stopped) && number != nil && number.at <= first {
				r = *number
			}
			switch x := r.(type) {
			case feStop:
				f, err = nil, x.err
			case feReject:
				f, err = nil, f.parseError(x)
			default:
				panic(r)
			}
		}
	}()
	p.source()
	if number != nil {
		panic(*number)
	}
	if p.late != nil {
		panic(*p.late)
	}
	return f, nil
}

// ---- tokens

func (p *feParser) tok() feToken { return p.ts[p.i] }

func (p *feParser) peek(n int) feToken {
	if p.i+n >= len(p.ts) {
		return p.ts[len(p.ts)-1]
	}
	return p.ts[p.i+n]
}

func (p *feParser) is(kinds ...string) bool { return slices.Contains(kinds, p.tok().kind) }

func (p *feParser) pos() token.Pos { return p.tf.Pos(p.tok().off) }

// last is the end of the token before the current one.
func (p *feParser) last() token.Pos {
	if p.i == 0 {
		return p.tf.Pos(0)
	}
	return p.tf.Pos(p.ts[p.i-1].end)
}

func (p *feParser) next() feToken {
	t := p.ts[p.i]
	if p.i < len(p.ts)-1 {
		p.i++
	}
	return t
}

func (p *feParser) got(kind string) bool {
	if p.is(kind) {
		p.next()
		return true
	}
	return false
}

func (p *feParser) want(kind string) token.Pos {
	at := p.pos()
	if !p.got(kind) {
		p.refuse("expected %q", kind)
	}
	return at
}

func (p *feParser) refuse(format string, a ...any) {
	t := p.tok()
	found := t.kind
	if t.lit != "" && t.lit != "\n" {
		found = t.lit
	}
	panic(feStop{unsupported(p.tf.PositionFor(p.pos(), false), "%s, found %q", fmt.Sprintf(format, a...), found)})
}

// separator ends a clause, a member or a statement. A closing bracket does so too.
func (p *feParser) separator() {
	if !p.got(";") && !p.is("}", ")", "") {
		p.refuse("expected the end of the line")
	}
}

// reject reports a syntax error at the current token, or refuses the file if this
// parser may have read something before it in another way than Gobra.
func (p *feParser) reject(format string, a ...any) {
	if p.doubt {
		p.refuse(format, a...)
	}
	panic(feReject{p.pos(), fmt.Sprintf(format, a...)})
}

// closing reports whether a bracket closes here, where an expression or a type has to
// start. Lists that may end in a comma, and clauses that may be empty, do not ask.
func (p *feParser) closing() bool { return p.is(")", "]", "}") }

// numbers finds the first integer that a name or a number follows on its line, as in 0b2,
// which is 0 and b2 for Gobra's lexer. No rule has the two side by side, except the
// annotations for a backend, which take any token.
func (p *feParser) numbers() *feReject {
	for i, t := range p.ts {
		if t.kind == "#backend" {
			return nil
		}
		if n := p.peekAt(i + 1); t.kind == "int" && (n.kind == "name" || n.kind == "int") {
			return &feReject{p.tf.Pos(n.off), fmt.Sprintf("unexpected %q after a number", n.lit)}
		}
	}
	return nil
}

func (p *feParser) peekAt(i int) feToken { return p.ts[min(i, len(p.ts)-1)] }

func (p *feParser) deeper() func() {
	if p.depth++; p.depth > maxFeDepth {
		p.refuse("nesting is too deep")
	}
	return func() { p.depth-- }
}

// inside parses f with composite literals allowed, as within brackets.
func (p *feParser) inside(f func()) {
	old, bare := p.level, p.bare
	p.level, p.bare = 1, false
	f()
	p.level, p.bare = old, bare
}

// control parses f as the head of a control statement.
func (p *feParser) control(f func()) {
	old := p.level
	p.level = -1
	f()
	p.level = old
}

func (p *feParser) name() *ast.Ident {
	at := p.pos()
	t := p.tok()
	if t.kind != "name" {
		p.refuse("expected a name")
	}
	p.next()
	return &ast.Ident{NamePos: at, Name: t.lit}
}

// declared is a name that @ may follow.
func (p *feParser) declared() *ast.Ident {
	id := p.name()
	if p.got("@") {
		p.f.shared[id] = true
	}
	return id
}

// ---- files and members

func (p *feParser) source() {
	f := &ast.File{}
	p.f.file = f
	member := func(op string, at token.Pos, m *feMember) {
		m.Op, m.From, m.To = op, at, p.last()
		f.Decls = append(f.Decls, m)
		p.separator()
	}
	for p.is("dup", "pkgInvariant") {
		at := p.pos()
		p.got("dup")
		p.want("pkgInvariant")
		member("pkgInvariant", at, &feMember{Body: p.expr()})
	}
	f.Package = p.want("package")
	f.Name = p.name()
	p.separator()
	for p.is("friendPkg") {
		at := p.pos()
		p.next()
		path := p.literal()
		member("friendPkg", at, &feMember{Types: []ast.Expr{path}, Body: p.expr()})
	}
	for p.is("import", "importRequires") {
		p.imports()
	}
	for !p.is("") {
		p.member()
		p.separator()
		p.doubt = false
	}
	if p.ats != 0 {
		p.refuse("@ is used outside a declaration")
	}
}

func (p *feParser) imports() {
	at := p.pos()
	pre := false
	required := func() {
		for p.got("importRequires") {
			p.expr()
			p.separator()
			pre = true
		}
	}
	required()
	d := &ast.GenDecl{TokPos: p.want("import"), Tok: token.IMPORT}
	one := func() {
		required()
		s := &ast.ImportSpec{}
		if p.is(".") {
			s.Name = &ast.Ident{NamePos: p.pos(), Name: "."}
			p.next()
		} else if p.is("name") {
			s.Name = p.name()
		}
		if !p.is("string") {
			p.refuse("expected an import path")
		}
		s.Path = p.literal()
		p.f.file.Imports = append(p.f.file.Imports, s)
		d.Specs = append(d.Specs, s)
	}
	if p.got("(") {
		d.Lparen = p.last() - 1
		for !p.is(")") {
			one()
			p.separator()
		}
		p.want(")")
	} else {
		one()
	}
	p.f.file.Decls = append(p.f.file.Decls, d)
	if pre {
		m := &feMember{Op: "importRequires"}
		m.From, m.To = at, p.last()
		p.f.file.Decls = append(p.f.file.Decls, m)
	}
	p.separator()
}

func (p *feParser) member() {
	add := func(d ast.Decl) { p.f.file.Decls = append(p.f.file.Decls, d) }
	ghost := p.got("ghost")
	switch {
	case p.is("const", "var", "type"):
		d := p.declaration()
		if ghost {
			for _, s := range d.Specs {
				p.f.ghost[s] = true
			}
		}
		add(d)
	case p.specStart() || p.is("func"):
		d := p.function()
		if ghost {
			p.f.ghost[d] = true
		}
		add(d)
	case ghost:
		p.refuse("expected a member after ghost")
	case p.is("pred"):
		add(p.predicate())
	default:
		if p.is("name") && p.peekIs(1, "name") { // T .. without implements
			p.next()
			p.reject("expected implements")
		}
		add(p.implementation())
	}
}

func (p *feParser) function() *ast.FuncDecl {
	spec := p.specification()
	p.noInvariant(spec)
	d := &ast.FuncDecl{Type: &ast.FuncType{Func: p.want("func")}}
	if p.is("(") {
		d.Recv = p.receiver()
	}
	d.Name = p.name()
	p.signature(d.Type)
	if p.is("{") {
		d.Body = p.body()
	}
	p.f.specs[d] = spec
	return d
}

// receiver is (x@ T), (x T) or (T).
func (p *feParser) receiver() *ast.FieldList {
	l := &ast.FieldList{Opening: p.want("(")}
	field := &ast.Field{}
	if p.is("name") && !p.peekIs(1, ")", ",", ".") {
		field.Names = []*ast.Ident{p.declared()}
	}
	field.Type = p.typ()
	if at := field.Type; p.late == nil && !feReceiverType(at) {
		p.late = &feReject{at.Pos(), "expected a declared type or a pointer to one"}
	}
	p.got(",")
	l.List = []*ast.Field{field}
	l.Closing = p.want(")")
	return l
}

func (p *feParser) peekIs(n int, kinds ...string) bool {
	return slices.Contains(kinds, p.peek(n).kind)
}

func (p *feParser) signature(t *ast.FuncType) {
	t.Params = p.parameters()
	switch {
	case p.is("("):
		t.Results = p.parameters()
	case p.typeStart():
		typ := p.typ()
		t.Results = &ast.FieldList{List: []*ast.Field{{Type: typ}}}
	}
}

// resultsOrOperand reads the signature of a function type in an expression. In
// func()(f()) the second parentheses may be results or, for a conversion, an operand.
func (p *feParser) resultsOrOperand(t *ast.FuncType) {
	doubt := p.doubt
	p.doubt = true
	p.signature(t)
	p.doubt = doubt || t.Results != nil
}

// parameters is a parenthesized list.
func (p *feParser) parameters() *ast.FieldList {
	type entry struct {
		ghost bool
		name  *ast.Ident
		typ   ast.Expr // nil if only a name was read
	}
	l := &ast.FieldList{Opening: p.want("(")}
	var es []entry
	named := false
	p.inside(func() {
		for !p.is(")") {
			e := entry{ghost: p.got("ghost")}
			if p.is("name") && !p.peekIs(1, ")", ",", ".") {
				e.name = p.name()
				e.typ = p.variadic()
				named = true
			} else {
				e.typ = p.variadic()
			}
			es = append(es, e)
			if !p.got(",") {
				break
			}
		}
	})
	l.Closing = p.want(")")
	// Unlike Go, Gobra takes parameters with and without names in one list. Names
	// separated by commas belong to the type that ends the group; without one, or
	// before a type that is no name or a new ghost, they are types themselves.
	var group []entry
	add := func(e entry, names []*ast.Ident) {
		f := &ast.Field{Names: names, Type: e.typ}
		p.f.ghost[f] = e.ghost
		l.List = append(l.List, f)
	}
	flush := func() {
		for _, e := range group {
			add(e, nil)
		}
		group = nil
	}
	for _, e := range es {
		if e.ghost {
			flush()
		}
		if e.name == nil {
			if _, name := e.typ.(*ast.Ident); !named || !name {
				flush()
				add(e, nil)
				continue
			}
			group = append(group, e)
			continue
		}
		var names []*ast.Ident
		ghost := e.ghost
		for _, g := range group {
			names = append(names, g.typ.(*ast.Ident))
			ghost = ghost || g.ghost
		}
		group = nil
		add(entry{ghost: ghost, typ: e.typ}, append(names, e.name))
	}
	flush()
	return l
}

func (p *feParser) variadic() ast.Expr {
	if p.is("...") {
		at := p.pos()
		p.next()
		return &ast.Ellipsis{Ellipsis: at, Elt: p.typ()}
	}
	return p.typ()
}

// body is a function body, which may start with a share clause.
func (p *feParser) body() *ast.BlockStmt {
	b := &ast.BlockStmt{Lbrace: p.want("{")}
	old := p.level
	p.level = 0
	if p.is("share") {
		at := p.pos()
		p.next()
		s := &feStmt{Op: "share"}
		for {
			id := p.name()
			p.f.shared[id] = true
			s.Args = append(s.Args, id)
			if !p.got(",") {
				break
			}
		}
		s.From, s.To = at, p.last()
		b.List = append(b.List, s)
		p.separator()
	}
	b.List = append(b.List, p.statements("}")...)
	p.level = old
	b.Rbrace = p.want("}")
	return b
}

func (p *feParser) predicate() *feMember {
	m := &feMember{Op: "pred"}
	m.From = p.want("pred")
	if p.is("(") {
		m.Recv = p.receiver()
	}
	m.Name = p.name()
	m.Args = p.parameters()
	if p.got("{") {
		p.inside(func() { m.Body = p.expr() })
		p.got(";")
		p.want("}")
	}
	m.To = p.last()
	return m
}

// implementation is T implements I { aliases and method proofs }. Extra holds the
// methods.
func (p *feParser) implementation() *feMember {
	m := &feMember{Op: "implements"}
	m.From = p.pos()
	m.Types = []ast.Expr{p.typ()}
	p.want("implements")
	m.Types = append(m.Types, p.typ())
	if p.got("{") {
		var methods []*ast.FuncDecl
		for !p.is("}") {
			if p.got("pred") {
				a := feAlias{name: p.name()}
				p.want(":=")
				a.value = p.expr()
				m.Aliases = append(m.Aliases, a)
				p.separator()
				continue
			}
			spec := &feSpec{pos: p.pos(), pure: p.got("pure")}
			late := p.late
			d := &ast.FuncDecl{Type: &ast.FuncType{Func: p.pos()}, Recv: p.receiver()}
			p.late = late // here Gobra takes any type name (visitNonLocalReceiver)
			d.Name = p.name()
			p.signature(d.Type)
			if p.is("{") {
				d.Body = p.body()
			}
			p.f.specs[d] = spec
			methods = append(methods, d)
			p.separator()
		}
		p.want("}")
		m.Extra = methods
	}
	m.To = p.last()
	return m
}

// ---- specifications

func (p *feParser) specStart() bool {
	return p.is("requires", "ensures", "preserves", "decreases", "pure", "trusted", "opaque", "mayInit", "opensInvariants", "atomic", "#backend")
}

func (p *feParser) specification() *feSpec {
	s := &feSpec{pos: p.pos()}
	for {
		at := p.pos()
		t := p.tok().kind
		switch t {
		case "requires", "ensures", "preserves", "invariant":
			p.next()
			s.clauses = append(s.clauses, feClause{t, at, p.expr()})
			p.want(";")
			continue
		case "decreases":
			s.measures = append(s.measures, p.measure())
			p.want(";")
			continue
		case "pure":
			s.pure = true
		case "trusted":
			s.trusted = true
		case "opaque":
			s.opaque = true
		case "mayInit":
			s.mayInit = true
		case "opensInvariants":
			s.opensInv = true
		case "atomic":
			s.atomic = true
		case "#backend":
			s.backend = true
			p.next()
			p.want("[")
			for depth := 1; depth > 0; {
				switch p.next().kind {
				case "[":
					depth++
				case "]":
					depth--
				case "":
					p.refuse("unfinished backend annotation")
				}
			}
			p.want(";")
			continue
		default:
			return s
		}
		p.next()
		if !p.got(";") && t != "pure" && t != "atomic" {
			p.refuse("expected the end of the line after %s", t)
		}
	}
}

// noInvariant refuses an invariant, which only a loop can have.
func (p *feParser) noInvariant(s *feSpec) {
	for _, c := range s.clauses {
		if c.kind == "invariant" {
			p.refuse("an invariant needs a loop")
		}
	}
}

func (p *feParser) measure() feMeasure {
	m := feMeasure{pos: p.want("decreases")}
	if !p.is(";", "if", "{", "for") {
		m.pos = p.pos()
		m.tuple = p.exprs()
		if len(m.tuple) == 1 {
			if id, ok := m.tuple[0].(*ast.Ident); ok && id.Name == "_" {
				m.tuple, m.wildcard = nil, true
			}
		}
	}
	if p.got("if") {
		m.cond = p.expr()
	}
	return m
}

// ---- declarations

func (p *feParser) declaration() *ast.GenDecl {
	t := p.next()
	d := &ast.GenDecl{TokPos: p.last() - token.Pos(t.end-t.off), Tok: map[string]token.Token{"const": token.CONST, "var": token.VAR, "type": token.TYPE}[t.kind]}
	one := func() {
		switch d.Tok {
		case token.TYPE:
			s := &ast.TypeSpec{Name: p.name()}
			if p.is("=") {
				s.Assign = p.pos()
				p.next()
			}
			s.Type = p.typ()
			d.Specs = append(d.Specs, s)
		case token.VAR:
			d.Specs = append(d.Specs, p.variables())
		default:
			d.Specs = append(d.Specs, p.constants(d.Specs))
		}
	}
	if p.got("(") {
		d.Lparen = p.last() - 1
		for !p.is(")") {
			one()
			p.separator()
		}
		d.Rparen = p.want(")")
		return d
	}
	one()
	return d
}

func (p *feParser) variables() *ast.ValueSpec {
	s := &ast.ValueSpec{Names: []*ast.Ident{p.declared()}}
	for p.got(",") {
		s.Names = append(s.Names, p.declared())
	}
	if !p.is("=") {
		s.Type = p.typ()
	}
	if p.got("=") {
		s.Values = p.exprs()
	}
	return s
}

// constants reads one line of a const block. Without a type and a value, it
// repeats those of the last line that has either.
func (p *feParser) constants(before []ast.Spec) *ast.ValueSpec {
	s := &ast.ValueSpec{Names: []*ast.Ident{p.name()}}
	for p.got(",") {
		s.Names = append(s.Names, p.name())
	}
	if !p.is(";", ")", "}", "", "=") {
		s.Type = p.typ()
		if !p.is("=") {
			p.refuse("expected a value")
		}
	}
	if p.got("=") {
		s.Values = p.exprs()
	}
	if s.Type == nil && s.Values == nil {
		for _, b := range slices.Backward(before) {
			v := b.(*ast.ValueSpec)
			if p.f.implicit[v] == nil && (v.Type != nil || v.Values != nil) {
				p.f.implicit[s] = v
				break
			}
		}
	}
	return s
}

// ---- types

func (p *feParser) typeStart() bool {
	switch p.tok().kind {
	case "name", "*", "(", "struct", "interface", "map", "chan", "func", "<-", "pred", "gpointer", "dict", "option", "domain", "adt":
		return true
	case "[":
		return true
	case "seq", "set", "mset":
		return p.peekIs(1, "[")
	case "ghost":
		return p.peekIs(1, "struct", "[")
	}
	return false
}

func (p *feParser) typ() ast.Expr {
	defer p.deeper()()
	at := p.pos()
	form := func(op string, args ...ast.Expr) ast.Expr {
		return &feForm{BadExpr: feSpan(at, p.last()), Op: op, Args: args}
	}
	boxed := func() ast.Expr {
		p.want("[")
		var t ast.Expr
		p.inside(func() { t = p.typ() })
		p.want("]")
		return t
	}
	switch k := p.tok().kind; k {
	case "name":
		var t ast.Expr = p.name()
		if p.is(".") {
			p.next()
			t = &ast.SelectorExpr{X: t, Sel: p.name()}
		}
		return t
	case "(":
		p.next()
		t := &ast.ParenExpr{Lparen: at}
		p.inside(func() { t.X = p.typ() })
		t.Rparen = p.want(")")
		return t
	case "*":
		p.next()
		return &ast.StarExpr{Star: at, X: p.typ()}
	case "[":
		p.next()
		if p.got("]") {
			return &ast.ArrayType{Lbrack: at, Elt: p.typ()}
		}
		t := &ast.ArrayType{Lbrack: at}
		if p.is("...") {
			// Only the type of a literal has no length, see operand.
			p.reject("expected an array length")
		} else {
			p.inside(func() { t.Len = p.expr() })
		}
		p.want("]")
		t.Elt = p.typ()
		return t
	case "map":
		p.next()
		t := &ast.MapType{Map: at, Key: boxed()}
		t.Value = p.typ()
		return t
	case "chan":
		p.next()
		t := &ast.ChanType{Begin: at, Dir: ast.SEND | ast.RECV}
		if p.got("<-") {
			t.Dir = ast.SEND
		}
		t.Value = p.typ()
		return t
	case "<-":
		p.next()
		p.want("chan")
		return &ast.ChanType{Begin: at, Dir: ast.RECV, Value: p.typ()}
	case "func":
		p.next()
		t := &ast.FuncType{Func: at}
		if p.operandType {
			p.resultsOrOperand(t)
		} else {
			p.signature(t)
		}
		return t
	case "struct":
		return p.structure()
	case "interface":
		return p.interfaces()
	case "seq", "set", "mset", "option", "gpointer":
		p.next()
		t := boxed()
		return form(k, t)
	case "dict":
		p.next()
		key := boxed()
		value := p.typ()
		return form(k, key, value)
	case "ghost":
		p.next()
		if p.is("struct") {
			t := p.structure()
			return form("ghost struct", t)
		}
		p.want("[")
		p.want("]")
		t := p.typ()
		return form("ghost slice", t)
	case "pred":
		p.next()
		p.want("(")
		var args []ast.Expr
		p.inside(func() {
			for !p.is(")") {
				args = append(args, p.typ())
				if !p.got(",") {
					break
				}
			}
		})
		p.want(")")
		return form(k, args...)
	case "domain":
		p.next()
		p.want("{")
		var clauses []feDomainClause
		for !p.is("}") {
			c := feDomainClause{pos: p.pos()}
			if p.got("axiom") {
				p.want("{")
				p.inside(func() { c.axiom = p.expr() })
				p.got(";")
				p.want("}")
			} else {
				c.typ = &ast.FuncType{Func: p.want("func")}
				c.name = p.name()
				p.signature(c.typ)
			}
			clauses = append(clauses, c)
			p.separator()
		}
		p.want("}")
		t := form(k).(*feForm)
		t.Extra = clauses
		return t
	case "adt":
		p.next()
		p.want("{")
		var clauses []feAdtClause
		for !p.is("}") {
			c := feAdtClause{name: p.name()}
			p.want("{")
			for !p.is("}") {
				c.fields = append(c.fields, p.field())
				p.separator()
			}
			p.want("}")
			clauses = append(clauses, c)
			p.separator()
		}
		p.want("}")
		t := form(k).(*feForm)
		t.Extra = clauses
		return t
	}
	if p.closing() {
		p.reject("expected a type")
	}
	p.refuse("expected a type")
	return nil
}

// field is a, b T or an embedded T.
func (p *feParser) field() *ast.Field {
	f := &ast.Field{}
	if p.is("name") && !p.peekIs(1, ";", "}", ".", "string") {
		f.Names = []*ast.Ident{p.name()}
		for p.got(",") {
			f.Names = append(f.Names, p.name())
		}
	}
	f.Type = p.typ()
	return f
}

func (p *feParser) structure() ast.Expr {
	t := &ast.StructType{Struct: p.want("struct"), Fields: &ast.FieldList{Opening: p.pos()}}
	p.want("{")
	for !p.is("}") {
		ghost := p.is("ghost") && !p.peekIs(1, "struct", "[")
		if ghost {
			p.next()
		}
		f := p.field()
		if p.is("string") {
			f.Tag = p.literal()
		}
		p.f.ghost[f] = ghost
		t.Fields.List = append(t.Fields.List, f)
		p.separator()
	}
	t.Fields.Closing = p.want("}")
	return t
}

func (p *feParser) interfaces() ast.Expr {
	t := &ast.InterfaceType{Interface: p.want("interface"), Methods: &ast.FieldList{Opening: p.pos()}}
	p.want("{")
	for !p.is("}") {
		f := &ast.Field{}
		if p.is("pred") {
			at := p.pos()
			p.next()
			f.Names = []*ast.Ident{p.name()}
			ft := &ast.FuncType{Params: p.parameters()}
			f.Type = &feForm{BadExpr: feSpan(at, p.last()), Op: "predicate", Type: ft}
		} else {
			ghost := p.got("ghost")
			spec := p.specification()
			if !ghost && spec.empty() && p.is("name") && !p.peekIs(1, "(") {
				f.Type = p.typ()
			} else {
				f.Names = []*ast.Ident{p.name()}
				ft := &ast.FuncType{}
				p.signature(ft)
				f.Type = ft
				p.f.specs[f] = spec
				p.f.ghost[f] = ghost
			}
		}
		t.Methods.List = append(t.Methods.List, f)
		p.separator()
	}
	t.Methods.Closing = p.want("}")
	return t
}

// feReceiverType is what Gobra's translator takes for the type of a receiver: a name
// that is not predeclared, or a pointer to one.
func feReceiverType(e ast.Expr) bool {
	e = feUnparen(e)
	if p, ok := e.(*ast.StarExpr); ok {
		e = feUnparen(p.X)
	} else if f, ok := e.(*feForm); ok && f.Op == "gpointer" {
		e = feUnparen(f.Args[0])
	}
	switch x := e.(type) {
	case *ast.Ident:
		return feBasic(x.Name) == nil
	case *ast.SelectorExpr:
		return true // the checker refuses it
	}
	return false
}
