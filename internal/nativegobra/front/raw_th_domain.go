package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Domains: a type of which nothing is known but its axioms, with functions that
// have no body. GhostMiscTyping.scala:45-50 and Desugar.scala:3472-3505 of
// v26.09. As upstream, the axioms are trusted: if they contradict each other,
// everything follows from them.

func init() {
	equal := func(r *jumpRun, e ast.Expr, s jumpState) any { return thEqual(r, e, s) }
	feAddTyping("domains", feTyping{
		Late:   thDomainFunctions,
		Types:  map[string]func(*feCheck, *feScope, ast.Expr) *feType{"type:domain": thDomainType},
		Bodies: thAxiomTypes,
	})
	feAddLowering("domains", feLowering{
		Entry: thAxioms,
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"bin:==:domain": equal, "bin:!=:domain": equal, "bin:===:domain": equal, "bin:!==:domain": equal,
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){"domain": thFreshDomain},
	})
}

// thDomain is one declaration, kept in feCheck.data.
type thDomain struct {
	name  string
	form  *feForm
	typ   *feType // of kind domain, set when the declaration is typed
	funcs []*feEntity
}

// thDomainFunc is the data of a domain function. call gives its value;
// feLowered.pureCall asks for it.
type thDomainFunc struct {
	name string
	fn   *feEntity
}

func thDomains(c *feCheck) []*thDomain {
	ds, _ := c.data["domains"].([]*thDomain)
	return ds
}

// thDomainOf is the domain with the underlying type t, or nil.
func thDomainOf(c *feCheck, t *feType) *thDomain {
	if t = feSingle(t); t == nil {
		return nil
	}
	u := feUnder(t)
	for _, d := range thDomains(c) {
		if d.typ != nil && d.typ == u {
			return d
		}
	}
	return nil
}

func (d *thDomain) sort() *logic.Sort { return logic.Opaque("domain " + d.name) }

// thDomainFunctions makes the functions names of the package: ghost, pure and
// without a body.
func thDomainFunctions(c *feCheck, add func(*ast.Ident, *feEntity)) {
	for _, d := range c.f.file.Decls {
		g, ok := d.(*ast.GenDecl)
		if !ok || g.Tok != token.TYPE {
			continue
		}
		for _, s := range g.Specs {
			s := s.(*ast.TypeSpec)
			x, ok := feUnparen(s.Type).(*feForm)
			if !ok || x.Op != "domain" || s.Assign.IsValid() {
				continue
			}
			dom := &thDomain{name: s.Name.Name, form: x}
			for _, k := range x.Extra.([]feDomainClause) {
				if k.name == nil {
					continue
				}
				n := &feEntity{kind: "func", ghost: true, spec: &feSpec{pos: k.pos, pure: true}, fn: &ast.FuncDecl{Name: k.name, Type: k.typ}}
				n.data = &thDomainFunc{k.name.Name, n}
				add(k.name, n)
				dom.funcs = append(dom.funcs, n)
			}
			c.data["domains"] = append(thDomains(c), dom)
		}
	}
}

func thDomainType(c *feCheck, _ *feScope, e ast.Expr) *feType {
	for _, d := range thDomains(c) {
		if d.form == e.(*feForm) {
			d.typ = &feType{Kind: "domain"}
			return d.typ
		}
	}
	c.refuse(e.Pos(), "a domain outside a type declaration")
	return feUnknown
}

// thAxiomTypes checks signatures and axioms when all types are known.
func thAxiomTypes(c *feCheck) {
	old := c.ghost
	c.ghost = true
	defer func() { c.ghost = old }()
	for _, d := range thDomains(c) {
		for _, n := range d.funcs {
			t := c.signature(n)
			if feBad(t) {
				continue
			}
			if t.Elem.Kind == "tuple" {
				c.report(n.spec.pos, "Uninterpreted functions must have exactly one return argument")
			}
			for _, a := range t.Args {
				if a.Kind == "variadic" {
					c.report(n.spec.pos, "variadic parameters are not allowed here")
				}
			}
		}
		for _, k := range d.form.Extra.([]feDomainClause) {
			if k.axiom == nil {
				continue
			}
			t := c.expr(&feScope{}, k.axiom, feBool)
			switch {
			case feBad(t):
			case !feAssignable(t, feBool):
				c.report(k.pos, "%s is not assignable to bool", t)
			case !c.pure(k.axiom, true):
				c.report(k.pos, "expected pure expression without permissions")
			}
		}
	}
}

// ---- meaning

// thAxioms makes the axioms of the file known in every function. They hold in
// every execution, so they belong to no path.
func thAxioms(r *jumpRun, s jumpState) jumpState {
	l, ok := r.lowering.(feLowered)
	if !ok {
		return s
	}
	for _, d := range thDomains(l.c) {
		for _, k := range d.form.Extra.([]feDomainClause) {
			if k.axiom == nil || r.err != nil {
				continue
			}
			from := thMark{names: r.terms.next, terms: r.logic().Size()}
			points := len(r.points)
			axiom := r.boolTerm(r.bool(k.axiom, s))
			if r.err != nil {
				return s
			}
			// The value of such an axiom would rest on something that nobody proves.
			if len(r.points) > points {
				r.stop(r.fail(k.pos, "an axiom with an expression that may have no value"))
				return s
			}
			// What the evaluation named has to go: no query mentions it.
			axiom, err := thExpand(r, from, nil)(axiom)
			if err != nil {
				r.stop(r.fail(k.pos, "this axiom: %v", err))
				return s
			}
			r.always(axiom)
		}
	}
	return s
}

func thFreshDomain(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	sort := thSort(r, t)
	if sort == nil {
		r.stop(unsupported(token.Position{}, "%s has a type that is not modelled", name))
		return nil, s
	}
	return thData{r.logic().Fresh(name, sort)}, s
}

// call is the value of the function for the operands of x.
func (f *thDomainFunc) call(r *jumpRun, x *ast.CallExpr, s jumpState) any {
	refuse := func(what string) any {
		if r.err == nil {
			r.stop(r.fail(x.Pos(), "%s of domain function %s is not modelled", what, f.name))
		}
		if t := feTypeOf(r, x); feScalar(t) == "int" {
			return sliceNum(0)
		}
		return sliceFalse
	}
	t, b := f.fn.typ, r.logic()
	if feBad(t) || len(t.Args) != len(x.Args) {
		return refuse("this use")
	}
	out := thSort(r, t.Elem)
	if out == nil {
		return refuse("the result")
	}
	var args []*logic.Term
	var sorts []*logic.Sort
	for i, a := range x.Args {
		v, want := thOperand(r, a, s), thSort(r, t.Args[i])
		if v == nil || want == nil || !want.Equal(v.Sort()) {
			return refuse("an operand")
		}
		args, sorts = append(args, v), append(sorts, want)
	}
	name := "domain function " + f.name
	if len(args) == 0 {
		return thOut(r, b.Const(name, out))
	}
	return thOut(r, b.Apply(b.Func(name, sorts, out), args...))
}
