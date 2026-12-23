package front

import (
	"go/ast"
	"go/token"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Interface values: conversion, zero value, equality, type assertion, typeOf,
// type[T] and isComparable. docs/parity-lanes/abstraction/INTERFACES.md states the
// rules and names the upstream sources.
//
// An interface value is one term of an opaque sort. absDyn gives its dynamic type.
// For each type T there are a function that puts a value of T into an interface and
// one that gets it back. A type is a term too: a function of its head, such as
// pointer or a struct with certain fields, applied to its parts. Types with other
// heads differ; that types with one head and other parts differ is known only where
// Gobra knows it, see absPrecise.

var absItfSort, absTypeSort = logic.Opaque("interface"), logic.Opaque("type")

// absItf is an interface value.
type absItf struct{ t *logic.Term }

func (v absItf) key() string                 { return "interface " + v.t.Key() }
func (v absItf) term(_ *jumpRun) *logic.Term { return v.t }

// fresh knows nothing of the value, not even its dynamic type.
func (v absItf) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, absAnyItf(r))
}

func absAnyItf(r *jumpRun) absItf { return absItf{r.logic().Fresh("interface", absItfSort)} }

// absTypeValue is the value of typeOf(i) and type[T].
type absTypeValue struct{ t *logic.Term }

func (v absTypeValue) key() string                 { return "type " + v.t.Key() }
func (v absTypeValue) term(_ *jumpRun) *logic.Term { return v.t }
func (v absTypeValue) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, absTypeValue{r.logic().Fresh("type", absTypeSort)})
}

func init() {
	feAddTyping("abstraction", feTyping{Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
		"assert type": absTypeAssertion,
		"form:typeOf": func(c *feCheck, _ *feScope, e ast.Expr) *feType {
			x := e.(*feForm).Args[0]
			if c.kindOf(c.typeOf(x)) != "interface" {
				c.report(x.Pos(), "typeOf expects an argument of an interface type, but got %s", c.typeOf(x))
				return feInvalid
			}
			return feSort
		},
		"form:type": func(*feCheck, *feScope, ast.Expr) *feType { return feSort },
		"form:isComparable": func(c *feCheck, _ *feScope, e ast.Expr) *feType {
			if k := c.kindOf(c.typeOf(e.(*feForm).Args[0])); k != "interface" && k != "type" {
				c.report(e.Pos(), "expected an interface or a type, but got an expression of type %s", c.typeOf(e.(*feForm).Args[0]))
				return feInvalid
			}
			return feBool
		},
	}})

	compare := func(negated, checked bool) func(*jumpRun, ast.Expr, jumpState) any {
		return func(r *jumpRun, e ast.Expr, s jumpState) any {
			same := absOf(r).sameItf(e, s, checked)
			if negated {
				return sliceNot(same)
			}
			return same
		}
	}
	types := func(negated bool) func(*jumpRun, ast.Expr, jumpState) any {
		return func(r *jumpRun, e ast.Expr, s jumpState) any {
			x := e.(*ast.BinaryExpr)
			a, ok1 := r.value(x.X, s).(absTypeValue)
			b, ok2 := r.value(x.Y, s).(absTypeValue)
			if !ok1 || !ok2 {
				r.stop(r.fail(e.Pos(), "a comparison of a type with something else"))
				return sliceFalse
			}
			same := termBool(r.logic().Eq(a.t, b.t))
			if negated {
				return sliceNot(same)
			}
			return same
		}
	}
	feAddLowering("abstraction", feLowering{
		Convert: map[string]func(*jumpRun, any, *feType, *feType, token.Pos) any{
			"interface": func(r *jumpRun, v any, from, to *feType, at token.Pos) any {
				a := absOf(r)
				a.demanded(from, to, at)
				return a.toItf(v, from, at)
			},
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){
			"interface": func(r *jumpRun, _ string, _ *feType, s jumpState) (any, jumpState) { return absAnyItf(r), s },
		},
		Several: map[string]func(*jumpRun, ast.Expr, jumpState) ([]any, jumpState){
			"assert type": func(r *jumpRun, e ast.Expr, s jumpState) ([]any, jumpState) {
				v, ok := absOf(r).safeAssertion(e.(*ast.TypeAssertExpr), s)
				return []any{v, ok}, s
			},
		},
		Zero: map[string]func(*jumpRun, *feType) any{
			"interface": func(r *jumpRun, _ *feType) any { return absOf(r).nilItf() },
		},
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"bin:==:interface": compare(false, true), "bin:!=:interface": compare(true, true),
			"bin:===:interface": compare(false, false), "bin:!==:interface": compare(true, false),
			"bin:==:type": types(false), "bin:!=:type": types(true),
			"assert type": func(r *jumpRun, e ast.Expr, s jumpState) any {
				return absOf(r).typeAssertion(e.(*ast.TypeAssertExpr), s)
			},
			"form:typeOf": func(r *jumpRun, e ast.Expr, s jumpState) any {
				a := absOf(r)
				return absTypeValue{a.dyn(a.itf(e.(*feForm).Args[0], s))}
			},
			"form:type": func(r *jumpRun, e ast.Expr, _ jumpState) any {
				x := e.(*feForm)
				return absTypeValue{absOf(r).typeTerm(feTypeOf(r, x.Type), e.Pos())}
			},
			"form:isComparable": func(r *jumpRun, e ast.Expr, s jumpState) any {
				a, x := absOf(r), e.(*feForm).Args[0]
				if v, ok := r.value(x, s).(absTypeValue); ok {
					return termBool(a.comparableType(v.t))
				}
				return termBool(a.comparable(a.itf(x, s)))
			},
		},
	})
}

// absTypeAssertion types x.(T).
func absTypeAssertion(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*ast.TypeAssertExpr)
	if x.Type == nil {
		c.refuse(x.Pos(), "x.(type) outside a type switch")
		return feUnknown
	}
	base, t := feSingle(c.typeOf(x.X)), c.typ(sc, x.Type)
	if feBad(t) {
		return t
	}
	itf, ok := feUnder(base).Itf.(*absInterface)
	if !ok {
		c.report(x.X.Pos(), "got %s, expected an interface", base)
		return feInvalid
	}
	if !itf.implemented(t) {
		c.report(x.Type.Pos(), "%s does not implement the interface %s", t, base)
		return feInvalid
	}
	return &feType{Kind: "single", Elem: t, Args: []*feType{t, feBool}}
}

// ---- types as terms

// absHead splits a type into its head and its parts. ok is false for a type that is
// not modelled. A named type has no parts: what it stands for does not count.
func absHead(t *feType) (head string, parts []*feType, ok bool) {
	switch t = feSingle(t); {
	case feBad(t):
		return "", nil, false
	case feIsInt(t):
		return feCanonical(t.Kind), nil, true
	}
	switch t.Kind {
	case "bool", "string", "float32", "float64":
		return t.Kind, nil, true
	case "named":
		return "named " + t.Decl.Name.Name, nil, true
	case "chan":
		// Gobra has one type for all directions, Go has three. See GO.md.
		return t.Kind, []*feType{t.Elem}, t.Dir == ast.SEND|ast.RECV
	case "pointer", "slice", "seq", "set", "mset", "option":
		return t.Kind, []*feType{t.Elem}, true
	case "gomap", "dict":
		return t.Kind, []*feType{t.Key, t.Elem}, true
	case "array":
		return "array " + t.Len.String(), []*feType{t.Elem}, true
	case "struct":
		var names strings.Builder
		for _, f := range t.Fields {
			if f.Ghost || f.Embedded {
				return "", nil, false
			}
			names.WriteString(" " + f.Name)
			parts = append(parts, f.Type)
		}
		return "struct" + names.String(), parts, !t.Ghost
	case "interface":
		itf, is := t.Itf.(*absInterface)
		if !is {
			return "", nil, false
		}
		members, _ := itf.all()
		return "interface{}", nil, len(members) == 0
	}
	return "", nil, false
}

// absTypeKey names a type. Two types have one key if and only if they are identical.
func absTypeKey(t *feType) (string, bool) {
	head, parts, ok := absHead(t)
	if !ok {
		return "", false
	}
	out := head + "("
	for _, p := range parts {
		k, ok := absTypeKey(p)
		if !ok {
			return "", false
		}
		out += k + ","
	}
	return out + ")", true
}

func (a *absRun) checker() *feCheck {
	l, ok := a.lowering.(feLowered)
	if !ok {
		return nil
	}
	return l.c
}

// headFacts numbers a head, and gives the parts back if Gobra knows them.
func (a *absRun) headFacts(t *logic.Term, head string, parts []*logic.Term) {
	c, b := a.checker(), a.logic()
	if c == nil {
		return
	}
	s := absTypes(c)
	if _, had := s.heads[head]; !had {
		s.heads[head] = int64(len(s.heads) + 1)
	}
	tag := b.Func("type head", []*logic.Sort{absTypeSort}, logic.IntSort())
	a.always(b.Eq(b.Apply(tag, t), b.Int(s.heads[head])))
	if !absPrecise(c)[head] {
		return
	}
	for i, p := range parts {
		get := b.Func("part "+strconv.Itoa(i)+" of "+head, []*logic.Sort{absTypeSort}, absTypeSort)
		a.always(b.Eq(b.Apply(get, t), p))
	}
}

// typeTerm is a type as a term, with what is true of it.
func (a *absRun) typeTerm(t *feType, at token.Pos) *logic.Term {
	b := a.logic()
	head, parts, ok := absHead(t)
	if !ok || a.checker() == nil {
		a.stop(a.fail(at, "the type %s in an interface", t))
		return b.Const("type nil", absTypeSort)
	}
	var terms []*logic.Term
	var sorts []*logic.Sort
	for _, p := range parts {
		terms, sorts = append(terms, a.typeTerm(p, at)), append(sorts, absTypeSort)
	}
	name := "type " + head
	var out *logic.Term
	if len(terms) == 0 {
		out = b.Const(name, absTypeSort)
	} else {
		out = b.Apply(b.Func(name, sorts, absTypeSort), terms...)
	}
	a.headFacts(out, head, terms)
	switch absComparableType(t) {
	case absAlways:
		a.always(a.comparableType(out))
	case absNever:
		a.always(b.Not(a.comparableType(out)))
	}
	return out
}

// absPrecise is the heads for which Gobra has axioms that types with other parts
// differ (genPreciseEqualityAxioms): those in the type of a v, ok := x.(T), and those
// in the receiver of a predicate with a body that stands for one of an interface.
func absPrecise(c *feCheck) map[string]bool {
	s := absTypes(c)
	if s.precise != nil {
		return s.precise
	}
	s.precise = map[string]bool{}
	var add func(t *feType)
	add = func(t *feType) {
		head, parts, ok := absHead(t)
		if !ok {
			return // a value of such a type is refused
		}
		s.precise[head] = true
		for _, p := range parts {
			add(p)
		}
	}
	safe := func(left int, right []ast.Expr) {
		if left != 2 || len(right) != 1 {
			return
		}
		if x, ok := feUnparen(right[0]).(*ast.TypeAssertExpr); ok && x.Type != nil && c.kindOf(c.typeOf(x.Type)) != "interface" {
			add(c.typeOf(x.Type))
		}
	}
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			safe(len(x.Lhs), x.Rhs)
		case *ast.ValueSpec:
			safe(len(x.Names), x.Values)
		}
		return true
	})
	for _, n := range s.needs {
		members, _ := n.itf.all()
		for name, m := range members {
			if m.n.kind != "pred" || feUnder(n.typ).Kind == "interface" {
				continue
			}
			if own := absMemberOf(c, n.typ, name); own != nil && own.kind == "pred" && !own.data.(*absDeclared).abstract {
				add(n.typ)
			}
		}
	}
	return s.precise
}

// ---- comparable

const (
	absAlways = iota + 1
	absNever
	absDepends // on the values in it, or Gobra says something else than Go
)

// absComparableType is compareKind for a type whose parts are known. Gobra takes a
// named struct or array for comparable whatever is in it, since the head has no
// parts there. Where that is wrong, nothing is said.
func absComparableType(t *feType) int {
	if feBad(t) {
		return absDepends
	}
	u := feUnder(feSingle(t))
	switch u.Kind {
	case "slice", "ghostslice", "gomap", "func", "chan":
		return absNever
	case "interface":
		return absDepends
	case "struct", "array", "seq", "set", "mset", "option", "dict":
		_, parts, ok := absHead(u)
		if !ok {
			return absDepends
		}
		out := absAlways
		for _, p := range parts {
			switch absComparableType(p) {
			case absDepends:
				return absDepends
			case absNever:
				out = absNever
			}
		}
		if out == absNever && feSingle(t).Kind == "named" {
			return absDepends
		}
		return out
	}
	return absAlways
}

func (a *absRun) comparableType(t *logic.Term) *logic.Term {
	b := a.logic()
	return b.Apply(b.Func("comparable type", []*logic.Sort{absTypeSort}, logic.BoolSort()), t)
}

func (a *absRun) comparable(i absItf) *logic.Term {
	b := a.logic()
	out := b.Apply(b.Func("comparable", []*logic.Sort{absItfSort}, logic.BoolSort()), i.t)
	a.always(b.Implies(a.comparableType(a.dyn(i)), out))
	return out
}

// ---- values

func (a *absRun) dyn(i absItf) *logic.Term {
	b := a.logic()
	return b.Apply(b.Func("dynamic type", []*logic.Sort{absItfSort}, absTypeSort), i.t)
}

// nilItf is the zero value. Its dynamic type is none that a program can name.
func (a *absRun) nilItf() absItf {
	b := a.logic()
	out, none := absItf{b.Const("nil interface", absItfSort)}, b.Const("type nil", absTypeSort)
	a.headFacts(none, "nil", nil)
	a.always(b.Eq(a.dyn(out), none), a.comparableType(none))
	return out
}

// termOf is a value of the executor as a term, or nil.
func (a *absRun) termOf(v any) *logic.Term {
	switch v := v.(type) {
	case sliceInt:
		return a.intTerm(v)
	case sliceBool:
		return a.boolTerm(v)
	case interface{ term(*jumpRun) *logic.Term }:
		return v.term(a.jumpRun)
	}
	return nil
}

// sortOf is the sort of the values of a type, and give makes one from a term. ok is
// false for a type whose values have another form.
func (a *absRun) sortOf(t *feType) (sort *logic.Sort, give func(*logic.Term) any, ok bool) {
	switch feScalar(t) {
	case "int":
		return logic.IntSort(), func(x *logic.Term) any { return a.termInt(x) }, true
	case "bool":
		return logic.BoolSort(), func(x *logic.Term) any { return termBool(x) }, true
	}
	if feBad(t) {
		return nil, nil, false
	}
	switch feUnder(feSingle(t)).Kind {
	case "interface":
		return absItfSort, func(x *logic.Term) any { return absItf{x} }, true
	case "pointer":
		return heapRefSort(), func(x *logic.Term) any { return heapPointer{ref: HeapRef{t: x}} }, true
	}
	return nil, nil, false
}

// inside gives the functions that put a value of type t into an interface and get
// it back.
func (a *absRun) inside(t *feType, at token.Pos) (put, get *logic.Func, give func(*logic.Term) any, ok bool) {
	b := a.logic()
	key, known := absTypeKey(t)
	sort, give, form := a.sortOf(t)
	if !known || !form || feUnder(feSingle(t)).Kind == "interface" {
		a.stop(a.fail(at, "a value of type %s in an interface", t))
		return nil, nil, nil, false
	}
	put = b.Func("interface of "+key, []*logic.Sort{sort}, absItfSort)
	return put, b.Func("content as "+key, []*logic.Sort{absItfSort}, sort), give, true
}

// toItf converts a value of the static type from to an interface.
func (a *absRun) toItf(v any, from *feType, at token.Pos) absItf {
	if i, ok := v.(absItf); ok {
		return i // from an interface, or converted already
	}
	t := feSingle(from)
	switch {
	case feBad(t):
		a.stop(a.fail(at, "a value without a type as an interface"))
		return a.nilItf()
	case t.Kind == "nil":
		return a.nilItf()
	case t.Kind == "untypedint":
		// Its dynamic type is integer in Gobra, as I read it, and int in Go.
		a.stop(a.fail(at, "an integer constant without a type as an interface"))
		return a.nilItf()
	case absComparableType(t) == absDepends:
		a.stop(a.fail(at, "a value of type %s, which may or may not be comparable, as an interface", t))
		return a.nilItf()
	}
	put, get, _, ok := a.inside(t, at)
	x := a.termOf(v)
	if !ok || x == nil {
		a.stop(a.fail(at, "this value as an interface"))
		return a.nilItf()
	}
	b := a.logic()
	out := absItf{b.Apply(put, x)}
	a.always(b.Eq(a.dyn(out), a.typeTerm(t, at)), b.Eq(b.Apply(get, out.t), x))
	return out
}

// itf is the value of e as an interface value.
func (a *absRun) itf(e ast.Expr, s jumpState) absItf {
	return a.toItf(a.value(e, s), feTypeOf(a.jumpRun, e), e.Pos())
}

// sameItf is equality with an interface on at least one side. checked asks for a
// comparable operand, as == does if both sides are interfaces and neither is nil.
func (a *absRun) sameItf(e ast.Expr, s jumpState, checked bool) sliceBool {
	var left, right ast.Expr
	switch x := e.(type) {
	case *ast.BinaryExpr:
		left, right = x.X, x.Y
	case *feForm:
		left, right = x.Args[0], x.Args[1]
	}
	l, r := a.itf(left, s), a.itf(right, s)
	c, b := a.checker(), a.logic()
	if a.err != nil || c == nil {
		a.stop(a.fail(e.Pos(), "interfaces outside the shared checker"))
		return sliceFalse
	}
	for _, side := range []ast.Expr{left, right} {
		if _, isNil := feIsNil(c, side); isNil || c.kindOf(c.typeOf(side)) != "interface" {
			checked = false
		}
	}
	if checked {
		goal := termBool(b.Or(a.comparable(l), a.comparable(r)))
		a.check(s, goal, failure("comparison_error", "incomparable_error"), a.at(e.Pos()))
	}
	return termBool(b.Eq(l.t, r.t))
}

// typeAssertion is x.(T) with one result.
func (a *absRun) typeAssertion(x *ast.TypeAssertExpr, s jumpState) any {
	v, is := a.content(x, s)
	if a.err != nil {
		return sliceFalse
	}
	a.check(s, is, failure("type_assertion_error", "failed_type_assertion"), a.at(x.Pos()))
	return v
}

// content is what x.(T) gives, and the condition that x has the dynamic type T.
// Where it does not hold, nothing is known of the content.
func (a *absRun) content(x *ast.TypeAssertExpr, s jumpState) (any, sliceBool) {
	b, i, t := a.logic(), a.itf(x.X, s), feTypeOf(a.jumpRun, x.Type)
	if a.err != nil {
		return sliceFalse, sliceFalse
	}
	if u := feUnder(feSingle(t)); u.Kind == "interface" {
		if head, _, ok := absHead(feSingle(t)); ok && head == "interface{}" {
			return i, sliceTrue // everything implements it
		}
		a.stop(a.fail(x.Type.Pos(), "a type assertion to an interface with methods or a name"))
		return sliceFalse, sliceFalse
	}
	put, get, give, ok := a.inside(t, x.Type.Pos())
	if !ok {
		return sliceFalse, sliceFalse
	}
	is, in := b.Eq(a.dyn(i), a.typeTerm(t, x.Type.Pos())), b.Apply(get, i.t)
	a.always(b.Implies(is, b.Eq(b.Apply(put, in), i.t)))
	return give(in), termBool(is)
}

// safeAssertion is v, ok := x.(T): the content, or the zero value of T. A choice
// between the two is made for integers, conditions and terms only.
func (a *absRun) safeAssertion(x *ast.TypeAssertExpr, s jumpState) (v any, ok sliceBool) {
	in, is := a.content(x, s)
	if a.err != nil {
		return sliceFalse, sliceFalse
	}
	t := feTypeOf(a.jumpRun, x.Type)
	_, give, form := a.sortOf(t)
	p, q := a.termOf(in), a.termOf(a.zero(x.Type))
	if !form || p == nil || q == nil {
		a.stop(a.fail(x.Pos(), "a type assertion with ok to the type %s", t))
		return sliceFalse, sliceFalse
	}
	return give(a.logic().Ite(a.boolTerm(is), p, q)), is
}
