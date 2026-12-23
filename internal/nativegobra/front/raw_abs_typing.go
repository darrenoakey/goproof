package front

import (
	"go/ast"
	"go/token"
)

// Typing of predicates, after GhostStmtTyping, GhostExprTyping, GhostMemberTyping
// and the predicate cases of ExprTyping in Gobra v26.09. A rule that is not
// modelled exactly refuses the file; it never reports an error.

// absTyped is what this lane keeps while a file is checked.
type absTyped struct {
	preds map[*feDecl]map[string]*feEntity // predicates with a receiver, by its type
	// Interfaces and implementation proofs, see raw_abs_interface.go.
	interfaces []*absInterface
	needs      []absNeed
	proofs     []absWritten
	heads      map[string]int64 // a number for each head of a type, see raw_abs_value.go
	precise    map[string]bool  // see absPrecise
	alike      bool             // two interfaces with the same signatures and other declarations were compared
	broken     int              // errors reported about interfaces
	closes     []*ast.CallExpr  // well-typed calls of close
	// Closures, see raw_abs_closure.go.
	lits          []absLit
	specs         map[*ast.Ident]bool // names of functions that are read as specifications
	closureProofs []absClosureCheck
}

func absTypes(c *feCheck) *absTyped {
	s, ok := c.data["abstraction"].(*absTyped)
	if !ok {
		s = &absTyped{preds: map[*feDecl]map[string]*feEntity{}, specs: map[*ast.Ident]bool{}, heads: map[string]int64{}}
		c.data["abstraction"] = s
	}
	return s
}

// absDeclared is the data of a feEntity of kind "pred".
type absDeclared struct {
	abstract bool // it cannot be folded
	pointer  bool // its receiver is a pointer
	pred     *absPredicate
}

func init() {
	feAddTyping("abstraction", feTyping{
		Types: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"type:interface": absInterfaceType,
			"type:predicate": func(c *feCheck, _ *feScope, e ast.Expr) *feType {
				c.refuse(e.Pos(), "a predicate signature outside an interface")
				return feUnknown
			},
			"type:pred": func(c *feCheck, sc *feScope, e ast.Expr) *feType {
				t := &feType{Kind: "pred"}
				for _, a := range e.(*feForm).Args {
					t.Args = append(t.Args, c.typ(sc, a))
				}
				return t
			},
		},
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"call:pred":          absCallRule,
			"form:acc:assertion": absAccess,
			"form:unfolding": func(c *feCheck, _ *feScope, e ast.Expr) *feType {
				x := e.(*feForm)
				if !c.pure(x.Args[1], true) {
					c.report(x.Args[1].Pos(), "expected a pure expression without permissions")
				}
				absFoldable(c, x.Args[0], true)
				return c.typeOf(x.Args[1])
			},
		},
		Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){
			"stmt:fold":   func(c *feCheck, _ *feScope, st ast.Stmt) { absFoldable(c, st.(*feStmt).Args[0], false) },
			"stmt:unfold": func(c *feCheck, _ *feScope, st ast.Stmt) { absFoldable(c, st.(*feStmt).Args[0], false) },
		},
		Members: map[string]bool{"pred": true, "implements": true},
		Names:   absNames,
		Resolve: absResolve,
		Bodies: func(c *feCheck) {
			absInterfaceBodies(c)
			absPredicateBodies(c)
			absProofBodies(c)
		},
		Last:    absLast,
		Select:  absSelect,
		Literal: absConstructor,
	})
}

// absMembers calls visit for each member of the file with this keyword.
func absMembers(c *feCheck, op string, visit func(*feMember)) {
	for _, d := range c.f.file.Decls {
		if m, ok := d.(*feMember); ok && m.Op == op {
			visit(m)
		}
	}
}

// ---- declarations

const absTrue = "PredTrue"

// absNames declares the predicates together with all other names of the package.
func absNames(c *feCheck, add func(*ast.Ident, *feEntity)) {
	absMembers(c, "pred", func(m *feMember) {
		n := &feEntity{kind: "pred", id: m.Name, ghost: true, data: &absDeclared{abstract: m.Body == nil}}
		switch {
		case m.Recv != nil:
			c.uses[m.Name] = n
		case m.Name.Name == absTrue: // the only built-in predicate without a receiver
			c.uses[m.Name] = n
			c.report(m.Name.Pos(), "got duplicate identifier %s", absTrue)
		default:
			add(m.Name, n)
		}
	})
}

// absSignature types the parameters of a predicate.
func absSignature(c *feCheck, n *feEntity, params *ast.FieldList) {
	n.fn = &ast.FuncDecl{Name: n.id, Type: &ast.FuncType{Params: params}}
	if t := c.signature(n); t != feInvalid {
		t.Elem = feAssert
	}
	feParams(params, func(f *ast.Field, _ *ast.Ident) {
		if _, variadic := f.Type.(*ast.Ellipsis); variadic {
			c.report(f.Pos(), "a predicate has no variadic parameter")
		}
	})
}

// absResolve runs when all types and methods are known.
func absResolve(c *feCheck) {
	s := absTypes(c)
	absMembers(c, "pred", func(m *feMember) {
		n := c.uses[m.Name]
		absSignature(c, n, m.Args)
		d := n.data.(*absDeclared)
		d.pred = &absPredicate{name: m.Name.Name, body: m.Body}
		if m.Recv != nil && !absReceiver(c, s, m, n) {
			d.pred = nil
			return
		}
		feParams(m.Args, func(_ *ast.Field, id *ast.Ident) { d.pred.params = append(d.pred.params, id) })
	})
}

// absReceiver adds a predicate to the members of its receiver's type.
func absReceiver(c *feCheck, s *absTyped, m *feMember, n *feEntity) bool {
	f, d := m.Recv.List[0], n.data.(*absDeclared)
	t := c.typ(&feScope{}, f.Type)
	if feBad(t) {
		return false
	}
	base := t
	if d.pointer = t.Kind == "pointer"; d.pointer {
		base = t.Elem
	}
	if t.Kind == "gpointer" {
		c.refuse(m.Pos(), "a receiver that is a ghost pointer")
		return false
	}
	if base.Kind != "named" {
		c.report(m.Pos(), "%s is not a receiver type", t)
		return false
	}
	switch feUnder(base).Kind {
	case "interface", "pointer", "gpointer", "adt", "domain":
		c.refuse(m.Pos(), "a predicate of %s", base)
		return false
	}
	if s.preds[base.Decl] == nil {
		s.preds[base.Decl] = map[string]*feEntity{}
	}
	name := m.Name.Name
	if _, field := c.fieldOf(base, name); field || c.methods[base.Decl][name] != nil || s.preds[base.Decl][name] != nil {
		c.refuse(m.Pos(), "two members with one name")
		return false
	}
	s.preds[base.Decl][name] = n
	d.pred.name = t.String() + "." + name
	var self *ast.Ident
	if len(f.Names) != 0 {
		self = f.Names[0]
	}
	d.pred.params = []*ast.Ident{self}
	return true
}

// absScope declares parameters in a new scope and runs body in it.
func absScope(c *feCheck, sc *feScope, lists []*ast.FieldList, kinds []string, ghost bool, body func(ok bool)) {
	c.open()
	defer c.close()
	ok := true
	for i, l := range lists {
		feParams(l, func(f *ast.Field, id *ast.Ident) {
			t := c.typ(sc, f.Type)
			ok = ok && !feBad(t)
			if id != nil {
				had := len(c.issues)
				c.define(sc, id, &feEntity{kind: kinds[i], typ: t, ghost: ghost || c.f.ghost[f], shared: c.f.shared[id]})
				ok = ok && had == len(c.issues)
			}
		})
	}
	body(ok)
}

func absPredicateBodies(c *feCheck) {
	absMembers(c, "pred", func(m *feMember) {
		old := c.ghost
		c.ghost = true
		defer func() { c.ghost = old }()
		sc := &feScope{}
		absScope(c, sc, []*ast.FieldList{m.Recv, m.Args}, []string{"param", "param"}, true, func(ok bool) {
			if m.Body != nil && feWorst(c.expr(sc, m.Body, nil)) == nil && ok {
				c.assertion(m.Body)
			}
		})
	})
}

// ---- names

// absPredicateOf finds a predicate declared for a type or for a pointer to it.
func absPredicateOf(c *feCheck, t *feType, name string) *feEntity {
	if t.Kind == "pointer" {
		t = t.Elem
	}
	if t.Kind != "named" {
		return nil
	}
	return absTypes(c).preds[t.Decl][name]
}

// absSelect is the type of x.f if f is a predicate or a member of an interface,
// and nil if another rule has to decide. base is nil if x.X is a type.
func absSelect(c *feCheck, sc *feScope, x *ast.SelectorExpr, base *feType) *feType {
	name := x.Sel.Name
	if base == nil {
		return absOfType(c, sc, x)
	}
	t := feSingle(base)
	if t == nil {
		return nil
	}
	switch u := feUnder(t); u.Kind {
	case "interface":
		n := u.Itf.(*absInterface).member(name)
		if n == nil {
			c.report(x.Sel.Pos(), "got unknown identifier %s", name)
			return feInvalid
		}
		c.uses[x.Sel] = n
		return n.typ
	case "chan":
		if t.Kind != "chan" {
			break // a named type has none of the built-in members
		}
		n := absChannelMember(c, t, x.Sel)
		if n == nil {
			c.report(x.Sel.Pos(), "%s has no member %s", t, name)
			return feInvalid
		}
		c.uses[x.Sel] = n
		return n.typ
	case "pointer":
		if absChannelNames[name] && feUnder(u.Elem).Kind == "chan" {
			c.refuse(x.Pos(), "a built-in member of a pointer to a channel")
			return feUnknown
		}
	}
	if t.Kind == "gpointer" && absPredicateOf(c, &feType{Kind: "pointer", Elem: t.Elem}, name) != nil {
		c.refuse(x.Pos(), "a predicate of a ghost pointer")
		return feUnknown
	}
	n := absPredicateOf(c, t, name)
	if n == nil {
		return nil
	}
	if n.data.(*absDeclared).pointer && t.Kind != "pointer" && !c.shared(x.X) {
		c.report(x.Sel.Pos(), "%s requires a shared receiver", name)
		return feInvalid
	}
	c.uses[x.Sel] = n
	return n.typ
}

// absOfType is T.P for a type T: P with the receiver as its first parameter.
func absOfType(c *feCheck, sc *feScope, x *ast.SelectorExpr) *feType {
	t := c.typ(sc, x.X)
	if feBad(t) {
		return t
	}
	var n *feEntity
	if u := feUnder(t); u.Kind == "interface" {
		n = u.Itf.(*absInterface).member(x.Sel.Name)
	} else if t.Kind == "chan" {
		n = absChannelMember(c, t, x.Sel)
	} else {
		n = absPredicateOf(c, t, x.Sel.Name)
	}
	if n == nil || n.kind != "pred" {
		return nil
	}
	if d := n.data.(*absDeclared); d.pointer && t.Kind != "pointer" {
		c.report(x.Sel.Pos(), "got unknown identifier %s", x.Sel.Name)
		return feInvalid
	}
	c.uses[x.Sel] = n
	c.asType[x.X], c.asType[feUnparen(x.X)] = true, true
	if n.typ == feInvalid {
		return feInvalid
	}
	return &feType{Kind: "func", Args: append([]*feType{t}, n.typ.Args...), Elem: feAssert}
}

// ---- predicate constructors

// absConstructor is the type of P{a, _}, or nil if x is a composite literal.
// Upstream decides by the names alone (PredicateConstructorRewriter).
func absConstructor(c *feCheck, sc *feScope, x *ast.CompositeLit) *feType {
	var holes []bool
	blank := false
	for _, e := range x.Elts {
		if _, keyed := e.(*ast.KeyValueExpr); keyed {
			return nil
		}
		id, ok := feUnparen(e).(*ast.Ident)
		hole := ok && id.Name == "_"
		holes, blank = append(holes, hole), blank || hole
	}
	base := feUnparen(x.Type)
	switch b := base.(type) {
	case *ast.Ident:
		n := c.pkg[b.Name]
		if b.Name == absTrue {
			return absConstructTrue(c, sc, x, blank)
		}
		if !blank && (n == nil || n.kind != "pred") {
			return nil
		}
		if c.lookup(b.Name) != n {
			c.refuse(x.Pos(), "a local name that hides a predicate")
			return feUnknown
		}
	case *ast.SelectorExpr:
		if id, ok := b.X.(*ast.Ident); ok && !blank {
			// The name of an import comes first, whatever else has it
			// (Parser.scala:569-587). A predicate with a receiver is not in q.P.
			if imports := c.qualifier(id); len(imports) != 0 {
				if u := imports[0].unit; u.broken || u.check.pkg[b.Sel.Name] == nil || u.check.pkg[b.Sel.Name].kind != "pred" {
					return nil
				}
				break
			}
			if n := c.pkg[id.Name]; n != nil && n.kind == "type" && n.typ != nil && feUnder(n.typ).Kind == "adt" {
				return nil
			}
			if !absMemberName(c, b.Sel.Name) {
				return nil
			}
		}
	default:
		return nil
	}
	fn := c.expr(sc, base, nil)
	var given, open, wanted []*feType
	types := []*feType{fn}
	for i, e := range x.Elts {
		if holes[i] {
			t := feNoResult // one too many is no error upstream
			if fn.Kind == "func" && i < len(fn.Args) {
				t = fn.Args[i]
			}
			c.types[feUnparen(e)] = t
			continue
		}
		var want *feType
		if fn.Kind == "func" && i < len(fn.Args) {
			want = fn.Args[i]
		}
		given = append(given, c.expr(sc, e, want))
	}
	if bad := feWorst(append(types, given...)...); bad != nil {
		return bad
	}
	if fn.Kind != "func" || fn.Elem.Kind != "assertion" {
		c.report(x.Pos(), "%s is not the base of a predicate constructor", fn)
		return feInvalid
	}
	for i, t := range fn.Args {
		if i < len(holes) && holes[i] {
			open = append(open, t)
		} else {
			wanted = append(wanted, t)
		}
	}
	if len(given)+len(wanted) != 0 && !feAssignableAll(given, wanted) {
		c.report(x.Pos(), "the arguments are not assignable to the parameters of the predicate")
		return feInvalid
	}
	return &feType{Kind: "pred", Args: open}
}

// absMemberName reports whether some predicate with a receiver has this name.
func absMemberName(c *feCheck, name string) bool {
	switch name {
	case "IsChannel", "SendChannel", "RecvChannel", "Closed", "ClosureDebt", "Token":
		return true
	}
	found := false
	absMembers(c, "pred", func(m *feMember) { found = found || m.Recv != nil && m.Name.Name == name })
	return found
}

// absConstructTrue is PredTrue{...}, which takes any arguments, but no hole.
func absConstructTrue(c *feCheck, sc *feScope, x *ast.CompositeLit, blank bool) *feType {
	redeclared := false
	absMembers(c, "pred", func(m *feMember) { redeclared = redeclared || m.Recv == nil && m.Name.Name == absTrue })
	if redeclared || c.lookup(absTrue) != nil {
		c.refuse(x.Pos(), "a use of a name that is declared twice")
		return feUnknown
	}
	if blank {
		c.report(x.Pos(), "partial application is not supported for built-in predicates")
		return feInvalid
	}
	args := c.exprs(sc, x.Elts, nil)
	if bad := feWorst(args...); bad != nil {
		return bad
	}
	id := feUnparen(x.Type).(*ast.Ident)
	c.types[id] = &feType{Kind: "func", Args: args, Elem: feAssert}
	c.uses[id] = &feEntity{kind: "pred", id: id, typ: c.types[id], ghost: true, data: &absDeclared{}}
	return &feType{Kind: "pred"}
}

// ---- instances

// absCallRule types P(a), x.P(a), and p(a) for a value p of a predicate type.
func absCallRule(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := e.(*ast.CallExpr)
	fn := feSingle(c.typeOf(x.Fun))
	if x.Ellipsis.IsValid() {
		c.refuse(x.Pos(), "... in a predicate instance")
		return feUnknown
	}
	if fn == nil || fn.Kind != "func" && fn.Kind != "pred" {
		c.refuse(x.Pos(), "this predicate instance")
		return feUnknown
	}
	had := len(c.issues)
	args := make([]*feType, len(x.Args))
	for i, a := range x.Args {
		args[i] = c.typeOf(a)
	}
	n := c.predicate(x)
	target := absCall{args: x.Args}
	if n != nil {
		target.pred = n.data.(*absDeclared).pred
		if sel, ok := feUnparen(x.Fun).(*ast.SelectorExpr); ok && !c.asType[sel.X] {
			target.args = append([]ast.Expr{sel.X}, x.Args...)
			if !c.pure(sel.X, true) {
				c.report(sel.X.Pos(), "expected a pure expression without permissions")
			}
		}
		for _, a := range x.Args {
			if !c.pure(a, true) {
				c.report(a.Pos(), "expected a pure expression without permissions")
			}
		}
	}
	if len(args)+len(fn.Args) != 0 && !feAssignableAll(args, fn.Args) {
		c.report(x.Pos(), "the arguments are not assignable to the parameters of the predicate")
	}
	if had != len(c.issues) {
		return feInvalid
	}
	if target.pred != nil {
		c.record(x, target) // absOf reads it
	}
	return feAssert
}

// absInstanceOf is the call in P(a), acc(P(a)) and acc(P(a), p), or nil.
func absInstanceOf(e ast.Expr) *ast.CallExpr {
	e = feUnparen(e)
	if f, ok := e.(*feForm); ok && f.Op == "acc" {
		e = feUnparen(f.Args[0])
	}
	call, _ := e.(*ast.CallExpr)
	return call
}

// absAccess types acc of something that is an assertion already.
func absAccess(c *feCheck, _ *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	call := absInstanceOf(x)
	if call == nil || c.predicate(call) == nil && feUnder(c.typeOf(call.Fun)).Kind != "pred" {
		c.report(x.Pos(), "expected a reference, a field or a predicate instance")
		return feInvalid
	}
	if len(x.Args) == 2 {
		id, ok := feUnparen(x.Args[1]).(*ast.Ident)
		if !(ok && id.Name == "_") && !feAssignable(c.typeOf(x.Args[1]), fePerm) {
			// Upstream has no rule for it, and fails later.
			c.refuse(x.Args[1].Pos(), "a permission amount of type %s", c.typeOf(x.Args[1]))
			return feUnknown
		}
	}
	return feAssert
}

// absFoldable is wellDefFoldable, and with inside the rest of the rule for
// unfolding.
func absFoldable(c *feCheck, e ast.Expr, inside bool) {
	call := absInstanceOf(e)
	if call == nil {
		c.refuse(e.Pos(), "this operand of fold or unfold")
		return
	}
	n := c.predicate(call)
	switch {
	case n != nil:
		if n.data.(*absDeclared).abstract {
			c.report(e.Pos(), "abstract predicates are not foldable")
		}
	case feUnder(c.typeOf(call.Fun)).Kind == "pred":
		if _, ok := feUnparen(call.Fun).(*ast.CompositeLit); !ok {
			c.report(e.Pos(), "expected a predicate constructor")
		}
		if inside {
			c.report(e.Pos(), "unfolding a predicate expression instance is not supported")
		}
	default:
		c.report(e.Pos(), "unexpected predicate access")
	}
}

// absAt is where a method of an interface starts, its contract included.
func absAt(c *feCheck, f *ast.Field) token.Pos {
	if s := c.f.specs[f]; s != nil {
		return s.pos
	}
	return f.Pos()
}
