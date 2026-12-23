package front

import (
	"go/ast"
	"go/token"
)

// Expressions. A type can stand where an expression can, as in Go's parser: the
// checker tells them apart.

type feBinary struct {
	prec int
	tok  token.Token // ILLEGAL for an operator that only Gobra has
}

// feBinaries follows the order of the alternatives in GobraParser.g4.
var feBinaries = map[string]feBinary{
	"*": {10, token.MUL}, "/": {10, token.QUO}, "%": {10, token.REM}, "<<": {10, token.SHL}, ">>": {10, token.SHR},
	"&": {10, token.AND}, "&^": {10, token.AND_NOT}, "+": {9, token.ADD}, "-": {9, token.SUB}, "|": {9, token.OR}, "^": {9, token.XOR},
	"++": {9, token.ILLEGAL}, "--*": {9, token.ILLEGAL}, "union": {8, token.ILLEGAL}, "intersection": {8, token.ILLEGAL},
	"setminus": {8, token.ILLEGAL}, "elem": {7, token.ILLEGAL}, "#": {7, token.ILLEGAL}, "subset": {7, token.ILLEGAL},
	"==": {6, token.EQL}, "!=": {6, token.NEQ}, "<": {6, token.LSS}, "<=": {6, token.LEQ}, ">": {6, token.GTR}, ">=": {6, token.GEQ},
	"===": {6, token.ILLEGAL}, "!==": {6, token.ILLEGAL}, "implements": {5, token.ILLEGAL}, "&&": {4, token.LAND}, "||": {3, token.LOR},
	"==>": {2, token.ILLEGAL}, "?": {1, token.ILLEGAL},
}

var feUnaries = map[string]token.Token{"+": token.ADD, "-": token.SUB, "!": token.NOT, "^": token.XOR, "&": token.AND, "<-": token.ARROW}

func (p *feParser) exprs() []ast.Expr {
	out := []ast.Expr{p.expr()}
	for p.got(",") {
		out = append(out, p.expr())
	}
	return out
}

func (p *feParser) expr() ast.Expr { return p.binary(1) }

func (p *feParser) form(at token.Pos, op string, args ...ast.Expr) *feForm {
	return &feForm{BadExpr: feSpan(at, p.last()), Op: op, Args: args}
}

func (p *feParser) binary(least int) ast.Expr {
	defer p.deeper()()
	x := p.unary()
	for {
		op := p.tok().kind
		b, ok := feBinaries[op]
		if !ok || b.prec < least || op == "++" && p.peekIs(1, ";", "{", "}", ")", "") {
			return x
		}
		at := p.pos()
		p.next()
		switch {
		case op == "?":
			var yes ast.Expr
			p.inside(func() { yes = p.expr() })
			p.want(":")
			no := p.binary(1)
			x = p.form(x.Pos(), "?:", x, yes, no)
		case op == "implements":
			use := p.specUse(p.level >= 0)
			f := p.form(x.Pos(), op, x)
			f.Extra = use
			x = f
		case op == "==>":
			y := p.binary(b.prec)
			x = p.form(x.Pos(), op, x, y)
		case b.tok == token.ILLEGAL:
			y := p.binary(b.prec + 1)
			x = p.form(x.Pos(), op, x, y)
		default:
			x = &ast.BinaryExpr{X: x, OpPos: at, Op: b.tok, Y: p.binary(b.prec + 1)}
		}
	}
}

// specUse is name or pkg.name, with parameters in braces if params is set.
func (p *feParser) specUse(params bool) *feSpecUse {
	u := &feSpecUse{fn: p.name()}
	if p.got(".") {
		u.fn = &ast.SelectorExpr{X: u.fn, Sel: p.name()}
	}
	if p.is("{") {
		if params {
			u.params = p.elements()
		} else {
			p.doubt = true // Gobra may read the braces as parameters
		}
	}
	return u
}

func (p *feParser) unary() ast.Expr {
	defer p.deeper()()
	at := p.pos()
	k := p.tok().kind
	switch k {
	case "*":
		p.next()
		return &ast.StarExpr{Star: at, X: p.unary()}
	case "+", "-", "!", "^", "&", "<-":
		if k == "<-" && p.peekIs(1, "chan") {
			break
		}
		p.next()
		return &ast.UnaryExpr{OpPos: at, Op: feUnaries[k], X: p.unary()}
	case "unfolding", "asserting":
		p.next()
		var what ast.Expr
		p.inside(func() { what = p.expr() })
		p.want("in")
		body := p.expr()
		return p.form(at, k, what, body)
	case "let":
		p.next()
		names := []*ast.Ident{p.declared()}
		for p.got(",") {
			names = append(names, p.declared())
		}
		p.want(":=")
		var args []ast.Expr
		p.inside(func() { args = p.exprs() })
		p.want("in")
		args = append(args, p.expr())
		f := p.form(at, k, args...)
		f.Extra = names
		return f
	case "forall", "exists":
		p.next()
		var vars []*ast.Field
		for !p.is(":") {
			v := &ast.Field{Names: []*ast.Ident{p.name()}}
			for p.got(",") {
				v.Names = append(v.Names, p.name())
			}
			v.Type = p.typ()
			vars = append(vars, v)
			if !p.got(",") {
				break
			}
		}
		if len(vars) == 0 {
			p.refuse("expected a bound variable")
		}
		if p.is("name") {
			p.reject("expected ::")
		}
		p.want(":")
		p.want(":")
		var triggers [][]ast.Expr
		for p.got("{") {
			p.inside(func() { triggers = append(triggers, p.exprs()) })
			p.want("}")
		}
		body := p.expr()
		f := p.form(at, k, body)
		f.Vars, f.Extra = vars, triggers
		return f
	}
	return p.postfix(p.operand())
}

func (p *feParser) literal() *ast.BasicLit {
	at := p.pos()
	t := p.next()
	kind := map[string]token.Token{"int": token.INT, "float": token.FLOAT, "imaginary": token.IMAG, "rune": token.CHAR, "string": token.STRING}[t.kind]
	if kind == token.ILLEGAL {
		p.i--
		p.refuse("expected a literal")
	}
	return &ast.BasicLit{ValuePos: at, Kind: kind, Value: t.lit}
}

// call is keyword(e, ..) with between least and most arguments.
func (p *feParser) call(least, most int) (args []ast.Expr) {
	p.want("(")
	p.inside(func() {
		if !p.is(")") {
			args = p.exprs()
		}
	})
	p.want(")")
	if len(args) < least || len(args) > most {
		p.refuse("wrong number of operands")
	}
	return args
}

func (p *feParser) operand() ast.Expr {
	at := p.pos()
	k := p.tok().kind
	switch k {
	case "name":
		id := p.name()
		if p.is("@") {
			p.next()
			p.ats++
			p.f.shared[id] = true
		}
		return id
	case "true", "false", "nil":
		p.next()
		return &ast.Ident{NamePos: at, Name: k}
	case "int", "float", "imaginary", "rune", "string":
		return p.literal()
	case "(":
		p.next()
		x := &ast.ParenExpr{Lparen: at}
		p.inside(func() { x.X = p.expr() })
		x.Rparen = p.want(")")
		return x
	case "?":
		if !p.pattern {
			break
		}
		p.next()
		return p.form(at, "?name", p.name())
	case "func", "requires", "ensures", "preserves", "decreases", "pure", "trusted", "opaque", "mayInit", "opensInvariants", "atomic", "#backend":
		return p.closure()
	case "len", "cap", "new", "make":
		if !p.peekIs(1, "(") {
			break
		}
		p.next()
		return &ast.Ident{NamePos: at, Name: k}
	case "old":
		p.next()
		var label *ast.Ident
		if p.got("[") {
			if p.is("#lhs") {
				label = &ast.Ident{NamePos: p.pos(), Name: "#lhs"}
				p.next()
			} else {
				label = p.name()
			}
			p.want("]")
		}
		f := p.form(at, k, p.call(1, 1)...)
		f.To, f.Extra = p.last(), label
		return f
	case "before", "typeOf", "isComparable", "low", "some", "get":
		p.next()
		args := p.call(1, 1)
		return p.form(at, k, args...)
	case "lowContext":
		p.next()
		p.call(0, 0)
		return p.form(at, k)
	case "acc":
		p.next()
		args := p.call(1, 2)
		return p.form(at, k, args...)
	case "rel":
		p.next()
		p.want("(")
		var args []ast.Expr
		p.inside(func() {
			args = append(args, p.expr())
			p.want(",")
			if p.is("-") {
				p.reject("expected an integer") // the grammar has a literal here
			}
			args = append(args, p.expr())
		})
		p.want(")")
		return p.form(at, k, args...)
	case "range":
		p.next()
		args := p.call(1, 1)
		return p.form(at, "range of", args...)
	case "domain":
		if p.peekIs(1, "(") {
			p.next()
			args := p.call(1, 1)
			return p.form(at, "domain of", args...)
		}
	case "writePerm", "noPerm":
		p.next()
		return p.form(at, k)
	case "none", "type":
		p.next()
		p.want("[")
		var t ast.Expr
		p.inside(func() { t = p.typ() })
		p.want("]")
		f := p.form(at, k)
		f.Type = t
		return f
	case "match":
		p.next()
		var on ast.Expr
		p.control(func() { on = p.expr() })
		var clauses []feMatchClause
		p.want("{")
		for !p.is("}") {
			c := p.matchCase()
			p.inside(func() { c.value = p.expr() })
			clauses = append(clauses, c)
			p.separator()
		}
		p.want("}")
		f := p.form(at, k, on)
		f.Extra = clauses
		return f
	case "reveal":
		p.next()
		x := p.postfix(p.operand())
		if _, ok := x.(*ast.CallExpr); !ok {
			// In reveal f(x).y and reveal f(x)[i] the call is revealed and then used.
			place := feRevealedCall(&x)
			if place == nil {
				p.refuse("reveal needs a call")
			}
			call := (*place).(*ast.CallExpr)
			*place = &feForm{BadExpr: feSpan(at, call.End()), Op: k, Args: []ast.Expr{call}}
			return x
		}
		return p.form(at, k, x)
	case "seq", "set", "mset", "dict":
		if p.peekIs(1, "(") {
			p.next()
			args := p.call(1, 1)
			return p.form(at, "to "+k, args...)
		}
		if k == "dict" || !p.peekIs(1, "[") {
			break
		}
		p.next()
		p.next()
		var lo, hi ast.Expr
		p.inside(func() {
			if lo = p.expr(); p.got("..") {
				hi = p.expr()
			}
		})
		p.want("]")
		if hi != nil {
			return p.form(at, k+" range", lo, hi)
		}
		return p.form(at, k, lo)
	}
	if k == "[" && p.peekIs(1, "...") && p.peekIs(2, "]") {
		p.next()
		t := &ast.ArrayType{Lbrack: at, Len: &ast.Ellipsis{Ellipsis: p.pos()}}
		p.next()
		p.next()
		t.Elt = p.typ()
		return t
	}
	if p.typeStart() {
		return p.typ()
	}
	if p.closing() {
		p.reject("expected an expression")
	}
	p.refuse("expected an expression")
	return nil
}

// feRevealedCall finds the one call that e selects from or indexes, or gives nil if
// there is none or if a second call makes it unclear which one is revealed.
func feRevealedCall(e *ast.Expr) *ast.Expr {
	for found := (*ast.Expr)(nil); ; {
		switch x := (*e).(type) {
		case *ast.CallExpr:
			if found != nil {
				return nil
			}
			found, e = e, &x.Fun
		case *ast.SelectorExpr:
			e = &x.X
		case *ast.IndexExpr:
			e = &x.X
		case *ast.SliceExpr:
			e = &x.X
		default:
			return found
		}
	}
}

func (p *feParser) matchCase() feMatchClause {
	c := feMatchClause{pos: p.pos()}
	if !p.got("default") {
		p.want("case")
		old := p.pattern
		p.pattern = true
		p.inside(func() { c.pattern = p.expr() })
		p.pattern = old
	}
	p.want(":")
	return c
}

// closure is a function literal, or a function type if nothing but the type is
// there.
func (p *feParser) closure() ast.Expr {
	at := p.pos()
	spec := p.specification()
	p.noInvariant(spec)
	c := &feClosure{typ: &ast.FuncType{Func: p.want("func")}}
	if p.is("name") {
		c.name = p.name()
	}
	// In func()(f()) the second parentheses may be results or an operand.
	doubt := p.doubt
	p.doubt = true
	p.signature(c.typ)
	p.doubt = doubt || !p.is("{") && c.typ.Results != nil
	if !p.is("{") {
		if c.name != nil || !spec.empty() {
			p.refuse("expected a function body")
		}
		return c.typ
	}
	c.body = p.body()
	f := p.form(at, "func")
	f.Extra = c
	p.f.specs[f] = spec
	return f
}

// elements is the part of a composite literal in braces.
func (p *feParser) elements() (out []ast.Expr) {
	p.want("{")
	element := func() ast.Expr {
		if p.is("{") {
			at := p.pos()
			l := &ast.CompositeLit{Lbrace: at, Elts: p.elements()}
			l.Rbrace = p.last() - 1
			return l
		}
		return p.expr()
	}
	p.inside(func() {
		for !p.is("}") {
			e := element()
			if p.is(":") {
				at := p.pos()
				p.next()
				e = &ast.KeyValueExpr{Key: e, Colon: at, Value: element()}
			}
			out = append(out, e)
			if !p.got(",") {
				break
			}
		}
	})
	p.want("}")
	return out
}

// feLiteralType reports whether braces after x are a literal. named is set if x
// is only a name, after which a block may start in a control clause.
func feLiteralType(x ast.Expr) (named, ok bool) {
	switch x := x.(type) {
	case *ast.Ident:
		return true, x.Name != "true" && x.Name != "false" && x.Name != "nil"
	case *ast.SelectorExpr:
		return true, true
	case *ast.ParenExpr:
		switch feUnparen(x).(type) {
		case *ast.Ident, *ast.SelectorExpr:
			return true, true
		}
	case *ast.ArrayType, *ast.MapType, *ast.StructType:
		return false, true
	case *feForm:
		switch x.Op {
		case "seq", "set", "mset", "dict", "option", "ghost struct", "ghost slice", "gpointer", "adt", "domain":
			return false, true
		}
	}
	return false, false
}

func (p *feParser) postfix(x ast.Expr) ast.Expr {
	for {
		at := p.pos()
		switch p.tok().kind {
		case ".":
			p.next()
			if !p.got("(") {
				x = &ast.SelectorExpr{X: x, Sel: p.name()}
				continue
			}
			t := &ast.TypeAssertExpr{X: x, Lparen: p.last() - 1}
			if !(p.is("type") && p.peekIs(1, ")")) {
				p.inside(func() { t.Type = p.typ() })
			} else {
				p.next()
			}
			t.Rparen = p.want(")")
			x = t
		case "[":
			p.next()
			p.inside(func() { x = p.index(x, at) })
		case "(":
			if p.bare {
				p.doubt = true
				return x
			}
			p.next()
			c := &ast.CallExpr{Fun: x, Lparen: at}
			p.inside(func() {
				for !p.is(")") {
					c.Args = append(c.Args, p.expr())
					if p.is("...") {
						c.Ellipsis = p.pos()
						p.next()
						p.got(",")
						break
					}
					if !p.got(",") {
						break
					}
				}
			})
			c.Rparen = p.want(")")
			x = c
			if p.got("as") {
				use := p.specUse(p.level >= 0)
				f := p.form(c.Pos(), "as", c)
				f.Extra = use
				x = f
			}
		case "{":
			named, ok := feLiteralType(x)
			if !ok || named && p.level < 0 {
				p.doubt = p.doubt || ok // T {..} may be a literal for Gobra
				return x
			}
			l := &ast.CompositeLit{Type: x, Lbrace: at, Elts: p.elements()}
			l.Rbrace = p.last() - 1
			x = l
		default:
			return x
		}
	}
}

// index is what follows x[, up to and with the closing bracket.
func (p *feParser) index(x ast.Expr, open token.Pos) ast.Expr {
	var parts [3]ast.Expr
	if !p.is(":") {
		parts[0] = p.expr()
	}
	switch {
	case p.is("]"):
		return &ast.IndexExpr{X: x, Lbrack: open, Index: parts[0], Rbrack: p.want("]")}
	case p.is("="):
		args := []ast.Expr{x, parts[0]}
		p.next()
		args = append(args, p.expr())
		for p.got(",") {
			args = append(args, p.expr())
			p.want("=")
			args = append(args, p.expr())
		}
		p.want("]")
		return p.form(x.Pos(), "update", args...)
	}
	p.want(":")
	s := &ast.SliceExpr{X: x, Lbrack: open, Low: parts[0]}
	if !p.is("]", ":") {
		s.High = p.expr()
	}
	if p.got(":") {
		if s.High == nil {
			if p.closing() {
				p.reject("expected an expression")
			}
			p.refuse("a slice with a capacity needs a high index")
		}
		s.Max, s.Slice3 = p.expr(), true
	}
	s.Rbrack = p.want("]")
	return s
}
