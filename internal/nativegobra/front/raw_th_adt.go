package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Algebraic data types: declarations, constructor literals, fields, tests and
// equality. GhostTypeTyping.scala, Assignability.scala:206-235 and
// AdtEncoding.scala of v26.09. docs/parity-lanes/solver/theories/RULES.md.

func init() {
	equal := func(r *jumpRun, e ast.Expr, s jumpState) any { return thEqual(r, e, s) }
	feAddTyping("theories", feTyping{
		Late:    thConstructors,
		Types:   map[string]func(*feCheck, *feScope, ast.Expr) *feType{"type:adt": thAdtType},
		Exprs:   map[string]func(*feCheck, *feScope, ast.Expr) *feType{"call:len:adt": func(*feCheck, *feScope, ast.Expr) *feType { return feInt }},
		Select:  thSelect,
		Literal: thLiteral,
	})
	feAddLowering("adts", feLowering{
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"lit:adt": thLiteralValue, "sel:adt": thSelectValue, "call:len:adt": thRankValue,
			"bin:==:adt": equal, "bin:!=:adt": equal, "bin:===:adt": equal, "bin:!==:adt": equal,
			"form:old:adt": func(r *jumpRun, e ast.Expr, s jumpState) any {
				return r.lowering.(feLowered).formValue(r, feUnparen(e).(*feForm), s, "")
			},
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){"adt": thFreshAdt},
		Zero:  map[string]func(*jumpRun, *feType) any{"adt": thZeroAdt},
	})
}

// thAdt is one declaration, kept in feCheck.data by its form and by its type.
type thAdt struct {
	name string
	typ  *feType // of kind adt, set when the declaration is typed
	cons []*thCon
}

type thCon struct {
	of     *thAdt
	name   string
	fields []feFieldType
}

func (k *thCon) field(name string) int {
	for i, f := range k.fields {
		if f.Name == name {
			return i
		}
	}
	return -1
}

func thAdts(c *feCheck) map[*feForm]*thAdt {
	m, ok := c.data["adts"].(map[*feForm]*thAdt)
	if !ok {
		m = map[*feForm]*thAdt{}
		c.data["adts"] = m
	}
	return m
}

func thAdtOf(c *feCheck, t *feType) *thAdt {
	if t = feSingle(t); t == nil {
		return nil
	}
	u := feUnder(t)
	for _, a := range thAdts(c) {
		if a.typ != nil && a.typ == u {
			return a
		}
	}
	return nil
}

// ---- typing

// thConstructors makes the constructors names of the package.
func thConstructors(c *feCheck, add func(*ast.Ident, *feEntity)) {
	for _, d := range c.f.file.Decls {
		g, ok := d.(*ast.GenDecl)
		if !ok || g.Tok != token.TYPE {
			continue
		}
		for _, s := range g.Specs {
			s := s.(*ast.TypeSpec)
			x, ok := feUnparen(s.Type).(*feForm)
			if !ok || x.Op != "adt" || s.Assign.IsValid() {
				continue
			}
			a := &thAdt{name: s.Name.Name}
			thAdts(c)[x] = a
			for _, k := range x.Extra.([]feAdtClause) {
				con := &thCon{of: a, name: k.name.Name}
				a.cons = append(a.cons, con)
				add(k.name, &feEntity{kind: "constructor", typ: c.uses[s.Name].typ, ghost: true, data: con})
			}
		}
	}
}

func thAdtType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	a := thAdts(c)[x]
	if a == nil {
		c.report(x.Pos(), "Adt types are only allowed within type declarations.")
		return feInvalid
	}
	members, twice := map[string]bool{}, false
	member := func(name string) {
		if members[name] {
			twice = true
			c.report(x.Pos(), "duplicate member %s", name)
		}
		members[name] = true
	}
	a.typ = &feType{Kind: "adt"}
	for i, k := range x.Extra.([]feAdtClause) {
		member("is" + k.name.Name)
		for _, f := range k.fields {
			t := c.typ(sc, f.Type) // a type that is not valid makes its field so
			if len(f.Names) == 0 {
				c.refuse(f.Pos(), "an embedded field of an ADT")
			}
			for _, id := range f.Names {
				member(id.Name)
				a.cons[i].fields = append(a.cons[i].fields, feFieldType{Name: id.Name, Type: t, Ghost: true})
			}
		}
	}
	if len(a.cons) == 0 {
		c.refuse(x.Pos(), "an ADT without constructors")
	}
	if twice {
		return feInvalid
	}
	return a.typ
}

// thPart is what a selection on an ADT means: a test, or a field.
type thPart struct {
	con   *thCon
	field int // -1 for a test
}

func thSelect(c *feCheck, _ *feScope, x *ast.SelectorExpr, base *feType) *feType {
	a := thAdtOf(c, base)
	if a == nil {
		return nil
	}
	if m, _ := c.method(base, x.Sel.Name); m != nil {
		for _, k := range a.cons {
			if "is"+k.name == x.Sel.Name || k.field(x.Sel.Name) >= 0 {
				c.refuse(x.Pos(), "a method with the name of a member of the ADT")
				return feUnknown
			}
		}
		return nil
	}
	for _, k := range a.cons {
		p, t := thPart{k, -1}, feBool
		if "is"+k.name != x.Sel.Name {
			if p.field = k.field(x.Sel.Name); p.field < 0 {
				continue
			}
			t = k.fields[p.field].Type
		}
		c.uses[x.Sel] = &feEntity{kind: "field", id: x.Sel, typ: t, ghost: true}
		c.record(x, p)
		return t
	}
	c.report(x.Sel.Pos(), "got unknown identifier %s", x.Sel.Name)
	return feInvalid
}

// thMade is what a literal means: a value, or nil, for each field.
type thMade struct {
	con    *thCon
	values []ast.Expr
}

// thConstructor is the constructor that the type of a literal or pattern names,
// or nil. It marks the name as read.
func thConstructor(c *feCheck, x *ast.CompositeLit) *thCon {
	id, ok := x.Type.(*ast.Ident)
	if !ok {
		return nil
	}
	n := c.lookup(id.Name)
	if n == nil || n.kind != "constructor" {
		return nil
	}
	c.uses[id], c.types[id], c.asType[id], c.within[id] = n, n.typ, true, c.ghost
	return n.data.(*thCon)
}

func thLiteral(c *feCheck, sc *feScope, x *ast.CompositeLit) *feType {
	k := thConstructor(c, x)
	if k == nil {
		return nil
	}
	made := thMade{k, make([]ast.Expr, len(k.fields))}
	var kids []*feType
	var at []int // the field of each element, -1 if there is none
	keyed := 0
	for i, e := range x.Elts {
		f := i
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			keyed++
			f = -1
			if id, ok := feUnparen(kv.Key).(*ast.Ident); ok {
				f = k.field(id.Name)
			}
			e = kv.Value
		} else if f >= len(k.fields) {
			f = -1
		}
		if l, ok := e.(*ast.CompositeLit); ok && l.Type == nil {
			c.refuse(e.Pos(), "a literal without a type in an ADT literal")
			return feUnknown
		}
		var want *feType
		if f >= 0 {
			want = k.fields[f].Type
			if made.values[f] != nil {
				c.refuse(e.Pos(), "a field with two values")
				return feUnknown
			}
			made.values[f] = e
		}
		kids, at = append(kids, c.expr(sc, e, want)), append(at, f)
	}
	for _, f := range k.fields {
		kids = append(kids, f.Type)
	}
	t := c.uses[x.Type.(*ast.Ident)].typ
	if bad := feWorst(append(kids, feUnder(t))...); bad != nil {
		return bad
	}
	switch {
	case keyed != 0 && keyed != len(x.Elts):
		c.report(x.Pos(), "for adt literals either all or none elements must be keyed")
		return feInvalid
	case keyed == 0 && len(x.Elts) != 0 && len(x.Elts) != len(k.fields):
		c.report(x.Pos(), "number of arguments does not match adt constructor")
		return feInvalid
	}
	for i, f := range at {
		if f < 0 {
			c.report(x.Pos(), "expected a field name of %s", k.name)
			return feInvalid
		}
		if !feAssignable(kids[i], k.fields[f].Type) {
			c.report(x.Pos(), "%s is not assignable to %s", kids[i], k.fields[f].Type)
			return feInvalid
		}
	}
	c.record(x, made)
	return t
}

// ---- values

// thData is a value of an ADT or a domain.
type thData struct{ t *logic.Term }

func (v thData) key() string                 { return "theory:" + v.t.Key() }
func (v thData) term(r *jumpRun) *logic.Term { return v.t }
func (v thData) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, thData{r.logic().Fresh(name, v.t.Sort())})
}

// thOut is the value for a term of any sort.
func thOut(r *jumpRun, t *logic.Term) any {
	if t.Sort().Kind() == logic.KindData {
		return thData{t}
	}
	return collOut(r, t)
}

// thSort is the sort of a type that a field may have, or nil. A sized integer
// has none: that its value is in range is not known of a field, and a
// counterexample could then use one that is not.
func thSort(r *jumpRun, t *feType) *logic.Sort {
	l, ok := r.lowering.(feLowered)
	if !ok || feBad(t) {
		return nil
	}
	b := r.logic()
	var todo []*thAdt
	sort := func(t *feType) *logic.Sort {
		if a := thAdtOf(l.c, t); a != nil {
			s := b.Datatype(a.name)
			if len(s.Constructors()) == 0 {
				todo = append(todo, a)
			}
			return s
		}
		if d := thDomainOf(l.c, t); d != nil {
			return d.sort()
		}
		if thPlain(t) {
			return collSort(t)
		}
		return nil
	}
	out := sort(t)
	done := map[*thAdt]bool{}
	for len(todo) > 0 {
		a := todo[0]
		todo = todo[1:]
		if done[a] {
			continue
		}
		done[a] = true
		var cons []logic.Constructor
		for _, k := range a.cons {
			con := logic.Constructor{Name: k.name}
			for _, f := range k.fields {
				s := sort(f.Type)
				if s == nil {
					r.stop(unsupported(token.Position{}, "field %s of ADT %s has a type that is not modelled", f.Name, a.name))
					return nil
				}
				con.Fields = append(con.Fields, logic.Field{Name: f.Name, Sort: s})
			}
			cons = append(cons, con)
		}
		b.Constructors(b.Datatype(a.name), cons...)
	}
	return out
}

// thPlain reports whether every value of the sort of t is one of the type.
func thPlain(t *feType) bool {
	u := feUnder(feSingle(t))
	if u == nil {
		return false
	}
	switch u.Kind {
	case "bool", "int", "untypedint", "string", "perm":
		return true
	case "seq", "set", "mset", "option":
		return thPlain(u.Elem)
	case "dict":
		return thPlain(u.Key) && thPlain(u.Elem)
	}
	return false
}

// thOperand is the term of an expression. It stops the run if there is none.
func thOperand(r *jumpRun, e ast.Expr, s jumpState) *logic.Term {
	t := thTerm(r, r.value(e, s))
	if t == nil && r.err == nil {
		r.stop(r.fail(e.Pos(), "a value of type %s has no term", feTypeOf(r, e)))
	}
	if r.err != nil {
		return nil
	}
	return t
}

func thFreshAdt(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	sort := thSort(r, t)
	if sort == nil {
		r.stop(unsupported(token.Position{}, "%s has a type that is not modelled", name))
		return nil, s
	}
	return thData{r.logic().Fresh(name, sort)}, s
}

// thZeroAdt is the default value: one that is fixed for the type and of which
// nothing is known, as X_default() in AdtEncoding.scala.
func thZeroAdt(r *jumpRun, t *feType) any {
	sort := thSort(r, t)
	if sort == nil {
		r.stop(unsupported(token.Position{}, "the default of %s is not modelled", t))
		return nil
	}
	return thData{r.logic().Const("default "+sort.String(), sort)}
}

func thZero(r *jumpRun, t *feType) any {
	switch feScalar(t) {
	case "int":
		return sliceNum(0)
	case "bool":
		return sliceFalse
	}
	if u := feUnder(feSingle(t)); u != nil && feLowerings.Zero[u.Kind] != nil {
		return feLowerings.Zero[u.Kind](r, t)
	}
	return nil
}

func thLiteralValue(r *jumpRun, e ast.Expr, s jumpState) any {
	made, ok := r.resolved(e).(thMade)
	sort := thSort(r, feTypeOf(r, e))
	if !ok || sort == nil {
		r.stop(r.fail(e.Pos(), "this literal is not modelled"))
		return nil
	}
	args := make([]*logic.Term, len(made.values))
	for i, v := range made.values {
		if v != nil {
			args[i] = thOperand(r, v, s)
		} else if args[i] = thTerm(r, thZero(r, made.con.fields[i].Type)); args[i] == nil {
			r.stop(r.fail(e.Pos(), "the default of field %s is not modelled", made.con.fields[i].Name))
		}
		if r.err != nil {
			return nil
		}
	}
	return thData{r.logic().Construct(sort, made.con.name, args...)}
}

func thSelectValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.SelectorExpr)
	p, ok := r.resolved(x).(thPart)
	if !ok {
		r.stop(r.fail(e.Pos(), "this member of an ADT is not modelled"))
		return nil
	}
	t := thOperand(r, x.X, s)
	if t == nil {
		return nil
	}
	return thPartOf(r, t, p)
}

func thPartOf(r *jumpRun, t *logic.Term, p thPart) any {
	b := r.logic()
	if p.field < 0 {
		return termBool(b.Is(t, p.con.name))
	}
	return thOut(r, b.Field(t, p.con.name, p.con.fields[p.field].Name))
}

func thRankValue(r *jumpRun, e ast.Expr, s jumpState) any {
	t := thOperand(r, feUnparen(e).(*ast.CallExpr).Args[0], s)
	if t == nil {
		return sliceNum(0)
	}
	return r.termInt(r.logic().Rank(t))
}

func thEqual(r *jumpRun, e ast.Expr, s jumpState) sliceBool {
	var x, y ast.Expr
	var not bool
	switch e := feUnparen(e).(type) {
	case *ast.BinaryExpr:
		x, y, not = e.X, e.Y, e.Op == token.NEQ
	case *feForm:
		x, y, not = e.Args[0], e.Args[1], e.Op == "!=="
	}
	t, u := thOperand(r, x, s), thOperand(r, y, s)
	if t == nil || u == nil {
		return sliceFalse
	}
	eq := r.logic().Eq(t, u)
	if not {
		eq = r.logic().Not(eq)
	}
	return termBool(eq)
}
