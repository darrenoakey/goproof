package front

import (
	"go/ast"
	"go/token"
	"slices"
)

// The walk visits every node once, from the inside out: it resolves names, opens
// scopes and types the children, and then asks for the rule of the node itself.
// The rule is a registered handler, or one of the core's own. It runs only when
// all children are well-defined.

// context is the type that the place of an expression asks for, or nil. An
// untyped constant takes it (getTypeFromCtxt in ExprTyping.scala). It is set by
// a declaration, an assignment, a return, a parameter, a literal of a sequence,
// set, slice or array, and by any other statement, where it is int.
func (c *feCheck) context(e ast.Expr) *feType {
	want := c.want[feUnparen(e)]
	if one := feSingle(want); one != nil { // such as the element m[k] of a map
		return one
	}
	return want
}

// rule runs the most specific handler of a construct: stem:kind, then stem.
func (c *feCheck) rule(sc *feScope, stem, kind string, e ast.Expr) (t *feType, found bool) {
	f := feExprs[stem+":"+kind]
	if f == nil {
		f = feExprs[stem]
	}
	if f == nil {
		return nil, false
	}
	return c.guarded(e.Pos(), func() *feType { return f(c, sc, e) }), true
}

// guarded runs a rule and gives a refusal without a position the one of its node.
func (c *feCheck) guarded(at token.Pos, f func() *feType) (t *feType) {
	defer func() {
		if r := recover(); r != nil {
			stop, ok := r.(feStop)
			if !ok {
				panic(r)
			}
			c.refuse(at, "%v", stop.err)
			t = feUnknown
		}
	}()
	if t = f(); t == nil {
		c.refuse(at, "a rule gave no type")
		t = feUnknown
	}
	return t
}

// worst is feUnknown or feInvalid if a type is one of them, and nil otherwise.
func feWorst(ts ...*feType) (bad *feType) {
	for _, t := range ts {
		if t == nil || t == feUnknown {
			return feUnknown
		}
		if t == feInvalid {
			bad = t
		}
	}
	return bad
}

// ---- types

// typ is the type that a type expression denotes.
func (c *feCheck) typ(sc *feScope, e ast.Expr) *feType {
	e = feUnparen(e)
	if t, ok := c.types[e]; ok {
		return t
	}
	c.asType[e], c.within[e] = true, c.ghost
	t := c.typeExpr(sc, e)
	c.types[e] = t
	return t
}

func (c *feCheck) typeExpr(sc *feScope, e ast.Expr) *feType {
	var kids []*feType
	switch x := e.(type) {
	case *ast.Ident:
		if t := feBasic(x.Name); t != nil {
			return t // Gobra's parser never looks such a name up
		}
		n := c.lookup(x.Name)
		switch {
		case n == nil && feForeign[x.Name]:
			c.refuse(x.Pos(), "type %s", x.Name)
			return feUnknown
		case n == nil:
			c.report(x.Pos(), "got unknown identifier %s", x.Name)
			return feInvalid
		case n.kind == "multiple":
			c.report(x.Pos(), "got duplicate identifier %s", x.Name)
			return feInvalid
		case n.kind == "constructor":
			c.refuse(x.Pos(), "a constructor as a type")
			return feUnknown
		case n.kind != "type" && c.hidden[x.Name]:
			c.refuse(x.Pos(), "%s, which is also a constructor, as a type", x.Name)
			return feUnknown
		case n.kind != "type":
			c.report(x.Pos(), "expected type, but got %s", x.Name)
			return feInvalid
		}
		c.uses[x] = n
		return c.aliased(n)
	case *ast.SelectorExpr:
		if t, own := c.qualifiedType(x); own {
			return t
		}
		// Any other qualified type is a constructor of an ADT.
		if base := c.typ(sc, x.X); feBad(base) {
			return base
		} else if c.member(base, x.Sel.Name) != nil || feUnder(base).Kind == "adt" {
			c.refuse(x.Pos(), "a member where a type is expected")
			return feUnknown
		}
		// A field needs a value before the dot.
		c.report(x.Sel.Pos(), "got unknown identifier %s", x.Sel.Name)
		return feInvalid
	case *ast.StructType:
		return c.structure(sc, x, false)
	case *ast.StarExpr:
		kids = append(kids, c.typ(sc, x.X))
	case *ast.ArrayType:
		if _, open := x.Len.(*ast.Ellipsis); open {
			c.refuse(x.Pos(), "[...] outside a literal")
			return feUnknown
		} else if x.Len != nil {
			kids = append(kids, c.expr(sc, x.Len, nil))
		}
		kids = append(kids, c.typ(sc, x.Elt))
	case *ast.MapType:
		kids = append(kids, c.typ(sc, x.Key), c.typ(sc, x.Value))
	case *ast.ChanType:
		kids = append(kids, c.typ(sc, x.Value))
	case *ast.Ellipsis:
		kids = append(kids, c.typ(sc, x.Elt))
	case *ast.FuncType:
		for _, l := range []*ast.FieldList{x.Params, x.Results} {
			if l != nil {
				for _, f := range l.List {
					kids = append(kids, c.typ(sc, f.Type))
				}
			}
		}
	case *feForm:
		if s, ok := x.Args, x.Op == "ghost struct"; ok {
			old := c.ghost
			c.ghost = true
			defer func() { c.ghost = old }()
			inner := s[0].(*ast.StructType)
			c.asType[inner], c.within[inner] = true, true
			c.types[inner] = c.structure(sc, inner, true)
			return c.types[inner]
		}
		for _, a := range x.Args {
			kids = append(kids, c.typ(sc, a))
		}
	}
	if bad := feWorst(kids...); bad != nil {
		return bad
	}
	key := feTypeKey(e)
	if f := feTypes[key]; f != nil {
		return c.guarded(e.Pos(), func() *feType { return f(c, sc, e) })
	}
	c.refuse(e.Pos(), "%s has no rule", key)
	return feUnknown
}

func (c *feCheck) structure(sc *feScope, x *ast.StructType, ghost bool) *feType {
	t, key := &feType{Kind: "struct", Ghost: ghost}, "type:struct"
	if ghost {
		key = "type:ghost struct"
	}
	var kids []*feType
	seen := map[string]bool{}
	for _, f := range x.Fields.List {
		ft := c.fieldType(sc, f)
		kids = append(kids, ft)
		if len(f.Names) == 0 && feTypes[key] == nil {
			c.refuse(f.Pos(), "an embedded field")
		}
		for _, id := range f.Names {
			if id.Name != "_" && seen[id.Name] && feTypes[key] == nil {
				c.refuse(id.Pos(), "two fields with one name")
			}
			seen[id.Name] = true
			t.Fields = append(t.Fields, feFieldType{Name: id.Name, Type: ft, Ghost: c.f.ghost[f]})
		}
	}
	if bad := feWorst(kids...); bad != nil {
		return bad
	}
	if f := feTypes[key]; f != nil { // a lane may take structs over
		return c.guarded(x.Pos(), func() *feType { return f(c, sc, x) })
	}
	return t
}

// fieldOf finds a field of a struct, or of a struct that t points to.
func (c *feCheck) fieldOf(t *feType, name string) (feFieldType, bool) {
	if t = feSingle(t); t == nil {
		return feFieldType{}, false
	}
	u := feUnder(t)
	if feIsPointer(u) {
		u = feUnder(u.Elem)
	}
	if u.Kind == "struct" {
		for _, f := range u.Fields {
			if f.Name == name {
				return f, true
			}
		}
	}
	return feFieldType{}, false
}

// member finds a method of a type or of a pointer to it, also a promoted one.
func (c *feCheck) member(t *feType, name string) *feEntity {
	n, _ := c.method(t, name)
	return n
}

// method is member with the embedded fields that lead to the method.
func (c *feCheck) method(t *feType, name string) (n *feEntity, path []string) {
	if t = feSingle(t); feBad(t) {
		return nil, nil
	}
	pointer := feIsPointer(t)
	if pointer {
		t = t.Elem
	}
	if feBad(t) {
		return nil, nil
	}
	if t.Kind == "named" { // a struct type without a name has promoted methods only
		if n = c.methods[t.Decl][name]; n != nil {
			return n, nil
		}
	}
	if pointer && feIsPointer(feUnder(t)) {
		// Promotion goes through one pointer (MemberResolution.scala:246), and the hooks
		// would take off a second one: that of **S, or of *P with type P *S.
		return nil, nil
	}
	feEach(func(h *feTyping) {
		if n == nil && h.Member != nil {
			n, path = h.Member(c, t, name)
		}
	})
	return n, path
}

// isType reports whether an expression in the place of an operand is a type.
func (c *feCheck) isType(e ast.Expr) bool {
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		if n := c.lookup(x.Name); n != nil {
			return n.kind == "type"
		}
		return feBasic(x.Name) != nil
	case *ast.StarExpr:
		return c.isType(x.X)
	case *ast.SelectorExpr:
		n, _ := c.qualified(x)
		return n != nil && n.kind == "type"
	case *ast.BasicLit, *ast.CallExpr:
		return false
	case *feForm:
		switch x.Op {
		case "seq", "set", "mset", "dict", "option", "gpointer", "ghost struct", "ghost slice", "pred", "adt", "domain":
			return true
		}
		return false
	}
	return feTypeKey(e) != ""
}

// ---- expressions

// expr types an expression in a place that asks for want, which may be nil.
func (c *feCheck) expr(sc *feScope, e ast.Expr, want *feType) *feType {
	e = feUnparen(e)
	if want != nil {
		c.want[e] = want
	}
	c.within[e] = c.ghost
	t := c.typeOperand(sc, e)
	c.types[e] = t
	return t
}

func (c *feCheck) exprs(sc *feScope, es []ast.Expr, want *feType) (out []*feType) {
	for _, e := range es {
		out = append(out, c.expr(sc, e, want))
	}
	return out
}

func (c *feCheck) typeOperand(sc *feScope, e ast.Expr) *feType {
	stem, kind := feExprStem(e), ""
	var kids []*feType
	if _, call := e.(*ast.CallExpr); !call && c.isType(e) {
		c.refuse(e.Pos(), "a type where a value is expected")
		return feUnknown
	}
	switch x := e.(type) {
	case *ast.Ident:
		return c.named(sc, x)
	case *ast.BasicLit:
	case *ast.BinaryExpr:
		kids = c.exprs(sc, []ast.Expr{x.X, x.Y}, nil)
	case *ast.UnaryExpr:
		kids = append(kids, c.expr(sc, x.X, nil))
	case *ast.StarExpr:
		kids = append(kids, c.expr(sc, x.X, nil))
	case *ast.SelectorExpr:
		return c.selection(sc, x)
	case *ast.IndexExpr:
		kids = c.exprs(sc, []ast.Expr{x.X, x.Index}, nil)
	case *ast.SliceExpr:
		kids = append(kids, c.expr(sc, x.X, nil))
		for _, i := range []ast.Expr{x.Low, x.High, x.Max} {
			if i != nil {
				kids = append(kids, c.expr(sc, i, nil))
			}
		}
	case *ast.TypeAssertExpr: // the rule types x.Type itself
		if x.Type == nil {
			c.refuse(e.Pos(), "x.(type) outside a switch")
			return feUnknown
		}
		kids = append(kids, c.expr(sc, x.X, nil))
	case *ast.CallExpr:
		return c.call(sc, x, false)
	case *ast.CompositeLit:
		if own := c.asked(x.Pos(), func(t *feTyping) *feType {
			if t.Literal == nil {
				return nil
			}
			return t.Literal(c, sc, x)
		}); own != nil {
			return own
		}
		t := c.literalType(sc, x)
		if bad := feWorst(t); bad != nil {
			return bad
		}
		if bad := c.elements(sc, x, t, feElementContext(x.Type)); bad != nil {
			return bad
		}
		c.types[e] = t // for the handler
		if !c.nestedLiterals(sc, x, e.Pos()) {
			return feInvalid
		}
		kind = feUnder(t).Kind
	case *feForm:
		return c.form(sc, stem, x)
	default:
		c.refuse(e.Pos(), "this expression has no rule")
		return feUnknown
	}
	if bad := feWorst(kids...); bad != nil {
		return bad
	}
	if len(kids) != 0 {
		kind = c.kindOf(kids[0])
		if _, two := e.(*ast.BinaryExpr); two && kind == "nil" {
			kind = c.kindOf(kids[1]) // nil == m belongs to the lane of m
		}
		if x, two := e.(*ast.BinaryExpr); two && (x.Op == token.EQL || x.Op == token.NEQ) && c.kindOf(kids[1]) == "interface" {
			kind = "interface"
		}
	}
	if t, ok := c.rule(sc, stem, kind, e); ok {
		return t
	}
	c.refuse(e.Pos(), "%s has no rule for %s", stem, kind)
	return feUnknown
}

func (c *feCheck) kindOf(t *feType) string {
	if t = feSingle(t); t == nil {
		return "tuple"
	}
	return feUnder(t).Kind
}

// literalType is the type of a composite literal; [...]T has as many elements
// as are written.
func (c *feCheck) literalType(sc *feScope, x *ast.CompositeLit) *feType {
	if x.Type == nil {
		c.refuse(x.Pos(), "a literal without a type")
		return feUnknown
	}
	if a, ok := x.Type.(*ast.ArrayType); ok {
		if _, open := a.Len.(*ast.Ellipsis); open {
			elem := c.typ(sc, a.Elt)
			if bad := feWorst(elem); bad != nil {
				return bad
			}
			t := &feType{Kind: "array", Elem: elem, Len: feNum(len(x.Elts))}
			c.types[a.Len], c.within[a.Len] = feInt, c.ghost // so that [...] counts as read
			c.types[a], c.asType[a], c.within[a] = t, true, c.ghost
			return t
		}
	}
	return c.typ(sc, x.Type)
}

// feElementContext reports whether the elements of a literal of this written type
// take the element type as their context: not for a name and not for [...]T
// (getTypeFromCtxt in ExprTyping.scala).
func feElementContext(typ ast.Expr) bool {
	switch x := feUnparen(typ).(type) {
	case *ast.Ident, *ast.SelectorExpr:
		return false
	case *ast.ArrayType:
		_, open := x.Len.(*ast.Ellipsis)
		return !open
	}
	return true
}

// nestedLiterals applies the rule of its kind to each literal inside x that has no
// type of its own, the inner ones first. Upstream has one property for the whole
// literal, so there is one error, at the outermost one.
func (c *feCheck) nestedLiterals(sc *feScope, x *ast.CompositeLit, at token.Pos) bool {
	one := func(e ast.Expr) bool {
		inner, ok := e.(*ast.CompositeLit)
		if !ok || inner.Type != nil {
			return true
		}
		if !c.nestedLiterals(sc, inner, at) {
			return false
		}
		had, kind := len(c.issues), c.kindOf(c.typeOf(inner))
		t, ok := c.rule(sc, "lit", kind, inner)
		if !ok {
			c.refuse(inner.Pos(), "a nested literal has no rule for %s", kind)
			return false
		}
		if len(c.issues) != had {
			why := c.issues[had].Message
			c.issues = c.issues[:had]
			c.report(at, "in a nested literal: %s", why)
			return false
		}
		return feWorst(t) == nil
	}
	for _, e := range x.Elts {
		if kv, keyed := e.(*ast.KeyValueExpr); keyed {
			if !one(kv.Key) || !one(kv.Value) {
				return false
			}
		} else if !one(e) {
			return false
		}
	}
	return true
}

// elements types what is between the braces. A literal inside without a type of
// its own has the one of the element, which is recorded for it. The result is
// nil if everything is well-defined.
func (c *feCheck) elements(sc *feScope, x *ast.CompositeLit, t *feType, direct bool) *feType {
	u := feUnder(t)
	var kids []*feType
	value := func(e ast.Expr, at, want *feType) {
		if inner, ok := e.(*ast.CompositeLit); ok && inner.Type == nil {
			c.types[inner] = at
			kids = append(kids, at)
			if bad := c.elements(sc, inner, at, false); bad != nil {
				c.types[inner] = bad
				kids = append(kids, bad)
			}
			return
		}
		kids = append(kids, c.expr(sc, e, want))
	}
	for i, e := range x.Elts {
		kv, keyed := e.(*ast.KeyValueExpr)
		switch u.Kind {
		case "struct":
			at := feInvalid
			if keyed {
				id, ok := kv.Key.(*ast.Ident)
				if !ok {
					c.refuse(kv.Pos(), "a field name was expected")
					return feUnknown
				}
				f, ok := c.fieldOf(u, id.Name)
				if !ok {
					c.report(id.Pos(), "got unknown identifier %s", id.Name)
					kids = append(kids, feInvalid)
				} else {
					c.uses[id] = &feEntity{kind: "field", id: id, typ: f.Type, ghost: f.Ghost}
					at = f.Type
				}
				value(kv.Value, at, nil)
				continue
			}
			if i < len(u.Fields) {
				at = u.Fields[i].Type
			}
			value(e, at, nil)
		case "array", "slice", "ghostslice", "seq", "set", "mset", "dict", "gomap":
			want := u.Elem
			if !direct || u.Kind == "dict" || u.Kind == "gomap" {
				want = nil
			}
			if keyed {
				value(kv.Key, u.Key, nil)
				value(kv.Value, u.Elem, want)
				continue
			}
			value(e, u.Elem, want)
		default:
			c.refuse(x.Pos(), "a literal of %s", t)
			return feUnknown
		}
	}
	return feWorst(kids...)
}

// named is a name in the place of a value.
func (c *feCheck) named(sc *feScope, x *ast.Ident) *feType {
	switch x.Name {
	case "true", "false":
		return feBool
	case "nil":
		return feNil
	case "iota":
		if !c.inConst {
			c.report(x.Pos(), "cannot use iota outside of constant declaration")
			return feInvalid
		}
		return feUntyped
	case "_":
		c.report(x.Pos(), "blank identifier is not allowed here")
		return feInvalid
	}
	n := c.lookup(x.Name)
	switch {
	case n == nil && feForeign[x.Name]:
		c.refuse(x.Pos(), "%s has no rule", x.Name)
		return feUnknown
	case n == nil:
		c.report(x.Pos(), "got unknown identifier %s", x.Name)
		return feInvalid
	case n.kind == "multiple":
		c.report(x.Pos(), "got duplicate identifier %s", x.Name)
		return feInvalid
	}
	c.uses[x] = n
	if c.pre && n.kind == "result" {
		c.report(x.Pos(), "output parameter %s cannot be referenced in a precondition", x.Name)
	}
	switch n.kind {
	case "const":
		c.constant(n)
	case "func":
		return c.signature(n)
	}
	if n.typ == nil {
		return feInvalid
	}
	return n.typ
}

// asked is the first type that a lane gives, or nil.
func (c *feCheck) asked(at token.Pos, ask func(t *feTyping) *feType) (own *feType) {
	feEach(func(t *feTyping) {
		if own != nil {
			return
		}
		theirs := true
		got := c.guarded(at, func() *feType {
			got := ask(t)
			if got == nil {
				theirs = false
				return feNoResult
			}
			return got
		})
		if theirs {
			own = got
		}
	})
	return own
}

// selection is x.f for a field or a method.
func (c *feCheck) selection(sc *feScope, x *ast.SelectorExpr) *feType {
	if t, own := c.qualifiedValue(x); own {
		return t
	}
	ask := func(base *feType) *feType {
		return c.asked(x.Pos(), func(t *feTyping) *feType {
			if t.Select == nil {
				return nil
			}
			return t.Select(c, sc, x, base)
		})
	}
	if c.isType(x.X) {
		if t := ask(nil); t != nil {
			return t
		}
		c.refuse(x.Pos(), "a member of a type")
		return feUnknown
	}
	base := c.expr(sc, x.X, nil)
	if base == feUnknown {
		return base
	}
	if t := ask(base); t != nil {
		return t
	}
	if m, path := c.method(base, x.Sel.Name); m != nil {
		if m.fn.Recv == nil {
			c.refuse(x.Pos(), "a method of an embedded interface")
			return feUnknown
		}
		t := c.signature(m)
		_, wants := feUnparen(m.fn.Recv.List[0].Type).(*ast.StarExpr)
		has := feIsPointer(feSingle(base))
		switch {
		case len(path) != 0 && wants != (has || c.shared(x.X)):
			c.refuse(x.Pos(), "this way to call a method of an embedded field")
			return feUnknown
		case len(path) != 0:
		case has && (!wants || c.shared(x.X)):
			c.refuse(x.Pos(), "this way to call a method on a pointer")
			return feUnknown
		case wants && !has && !c.shared(x.X):
			c.report(x.Sel.Pos(), "%s requires a shared receiver", x.Sel.Name)
			return feInvalid
		}
		c.uses[x.Sel] = m
		if len(path) != 0 {
			c.promoted[x.Sel] = path
		}
		return t
	}
	if f := feExprs["sel"]; f != nil { // a lane may take members over
		return c.guarded(x.Pos(), func() *feType { return f(c, sc, x) })
	}

	if f, ok := c.fieldOf(base, x.Sel.Name); ok {
		c.uses[x.Sel] = &feEntity{kind: "field", id: x.Sel, typ: f.Type, ghost: f.Ghost}
		return f.Type
	}
	switch c.kindOf(base) {
	case "adt", "domain", "interface", "chan", "pred", "import":
		c.refuse(x.Pos(), "a member of %s", base)
		return feUnknown
	}
	// Also if x.X itself has an error: a value without a type has no members.
	c.report(x.Sel.Pos(), "got unknown identifier %s", x.Sel.Name)
	return feInvalid
}

// throughPointer reports whether a field that a struct has from embedded ones lies
// behind an embedded pointer.
func (c *feCheck) throughPointer(t *feType, name string) bool {
	type place struct {
		t       *feType
		pointer bool
	}
	level, seen := []place{{feSingle(t), false}}, map[*feDecl]bool{}
	for len(level) != 0 {
		var next []place
		for _, p := range level {
			if feBad(p.t) || p.t.Kind == "named" && seen[p.t.Decl] {
				continue
			}
			if p.t.Kind == "named" {
				seen[p.t.Decl] = true
			}
			u := feUnder(p.t)
			if u.Kind != "struct" {
				continue
			}
			for _, f := range u.Fields {
				if f.Name == name {
					return p.pointer
				}
				if f.Embedded && !feBad(f.Type) {
					in, behind := f.Type, p.pointer
					if feIsPointer(in) {
						in, behind = in.Elem, true
					}
					next = append(next, place{in, behind})
				}
			}
		}
		level = next
	}
	return false
}

// shared reports whether & may be applied: a variable declared with @, a part of
// one, or anything behind a pointer or a slice.
func (c *feCheck) shared(e ast.Expr) bool {
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		return c.uses[x] != nil && c.uses[x].variable() && c.uses[x].shared
	case *ast.StarExpr:
		return true
	case *ast.SelectorExpr:
		base := c.typeOf(x.X)
		return c.kindOf(base) == "pointer" || c.kindOf(base) == "gpointer" || c.throughPointer(base, x.Sel.Name) || c.shared(x.X)
	case *ast.IndexExpr:
		switch c.kindOf(c.typeOf(x.X)) {
		case "slice", "ghostslice", "variadic", "pointer", "gpointer":
			return true
		case "array":
			return c.shared(x.X)
		}
	}
	return false
}

// call is a conversion, or a call of a function or method. len and its like have
// keys of their own.
func (c *feCheck) call(sc *feScope, x *ast.CallExpr, reveal bool) *feType {
	stem := feExprStem(x)
	if stem != "call" {
		var kids []*feType
		for i, a := range x.Args {
			if i == 0 && (stem == "call:new" || stem == "call:make") {
				kids = append(kids, c.typ(sc, a))
				continue
			}
			var want *feType
			if stem == "call:make" {
				want = feInt
			}
			kids = append(kids, c.expr(sc, a, want))
		}
		if bad := feWorst(kids...); bad != nil {
			return bad
		}
		if len(kids) == 0 && stem == "call:close" {
			c.report(x.Pos(), "close needs a channel")
			return feInvalid
		}
		if len(kids) == 0 {
			c.refuse(x.Pos(), "%s without an operand", stem)
			return feUnknown
		}
		if t, ok := c.rule(sc, stem, c.kindOf(kids[0]), x); ok {
			return t
		}
		c.refuse(x.Pos(), "%s has no rule for %s", stem, kids[0])
		return feUnknown
	}
	if c.isType(x.Fun) {
		to := c.typ(sc, x.Fun)
		args := c.exprs(sc, x.Args, nil)
		if bad := feWorst(append(args, to)...); bad != nil {
			return bad
		}
		if len(args) != 1 || x.Ellipsis.IsValid() {
			c.refuse(x.Pos(), "a conversion has one operand")
			return feUnknown
		}
		if t, ok := c.rule(sc, "call:conversion", c.kindOf(to), x); ok {
			return t
		}
		c.refuse(x.Pos(), "a conversion to %s has no rule", to)
		return feUnknown
	}
	fn := c.expr(sc, x.Fun, nil)
	if fn == feUnknown {
		return fn
	}
	var wants []*feType
	if u := feUnder(fn); fn != feInvalid && (u.Kind == "func" || u.Kind == "pred") {
		wants = u.Args
	}
	var args []*feType
	for i, a := range x.Args {
		var want *feType
		switch n := len(wants); {
		case n > 0 && i >= n-1 && wants[n-1].Kind == "variadic":
			want = wants[n-1].Elem
		case i < n:
			want = wants[i]
		}
		args = append(args, c.expr(sc, a, want))
	}
	if bad := feWorst(append(args, fn)...); bad != nil {
		return bad
	}
	if c.predicate(x) != nil || feUnder(fn).Kind == "pred" {
		if reveal {
			c.report(x.Pos(), "cannot reveal a predicate instance")
			return feInvalid
		}
		if t, ok := c.rule(sc, "call:pred", "", x); ok {
			return t
		}
	}
	n := c.callee(x)
	if fn.Kind != "func" || n == nil || x.Ellipsis.IsValid() {
		c.refuse(x.Pos(), "a call of something other than a declared function")
		return feUnknown
	}
	ok := true
	if reveal && !n.spec.opaque {
		c.report(x.Pos(), "cannot reveal call to non-opaque function")
		ok = false
	}
	if (len(args) != 0 || len(fn.Args) != 0) && !feAssignableAll(args, fn.Args) {
		c.report(x.Pos(), "the arguments are not assignable to the parameters of %s", n.id.Name)
		ok = false
	}
	if !ok {
		return feInvalid
	}
	return fn.Elem
}

// callee is the function or method that a call names, or nil.
func (c *feCheck) callee(x *ast.CallExpr) *feEntity {
	var n *feEntity
	switch f := feUnparen(x.Fun).(type) {
	case *ast.Ident:
		n = c.uses[f]
	case *ast.SelectorExpr:
		n = c.uses[f.Sel]
	}
	if n == nil || n.kind != "func" && n.kind != "method" {
		return nil
	}
	return n
}

// ---- forms

func (c *feCheck) form(sc *feScope, stem string, x *feForm) *feType {
	old := c.ghost
	defer func() { c.ghost = old }()
	if x.Op != "reveal" && x.Op != "unfolding" && x.Op != "asserting" && x.Op != "func" && x.Op != "as" {
		c.ghost = true
	}
	var kids []*feType
	done := func(t *feType, rule func() bool) *feType {
		if bad := feWorst(kids...); bad != nil {
			return bad
		}
		had := len(c.issues)
		if ok := rule(); !ok || had != len(c.issues) {
			return feInvalid
		}
		return t
	}
	check := func(ok bool, at ast.Expr, format string, a ...any) {
		if !ok {
			c.report(at.Pos(), format, a...)
		}
	}
	isBool := func(e ast.Expr) {
		check(feAssignable(c.typeOf(e), feBool), x, "%s is not assignable to bool", c.typeOf(e))
	}
	switch x.Op {
	case "reveal":
		call := x.Args[0].(*ast.CallExpr)
		if feExprStem(call) != "call" || c.isType(call.Fun) {
			t := c.expr(sc, call, nil)
			if feBad(t) {
				return t
			}
			c.report(x.Pos(), "only calls to pure functions and pure methods can be revealed")
			return feInvalid
		}
		t := c.call(sc, call, true)
		c.types[call] = t
		return t
	case "==>":
		kids = c.exprs(sc, x.Args, nil)
		return done(feWorstOr(c.typeOf(x.Args[1])), func() bool {
			isBool(x.Args[0])
			return c.assertion(x.Args[1])
		})
	case "?:":
		kids = c.exprs(sc, x.Args, nil)
		t := feMergeType(kids[1], kids[2])
		return done(t, func() bool {
			isBool(x.Args[0])
			check(t != nil, x, "%s is not mergeable with %s", kids[1], kids[2])
			check(c.pure(x.Args[0], true), x.Args[0], "expected a pure expression without permissions")
			for _, a := range x.Args[1:] {
				check(c.pure(a, false), a, "expected a pure expression")
			}
			return true
		})
	case "===", "!==":
		kids = c.exprs(sc, x.Args, nil)
		return done(feBool, func() bool {
			check(feGhostComparable(kids[0], kids[1]), x, "%s is not comparable in ghost with %s", kids[0], kids[1])
			return true
		})
	case "old":
		if c.pre {
			c.report(x.Pos(), "old not permitted in precondition")
		}
		if label, _ := x.Extra.(*ast.Ident); label != nil {
			if label.Name == "#lhs" {
				c.refuse(x.Pos(), "old[#lhs]")
			}
			if !c.label(label) {
				kids = append(kids, feInvalid)
			}
		}
		kids = append(kids, c.expr(sc, x.Args[0], nil))
		return done(c.typeOf(x.Args[0]), func() bool {
			check(c.pure(x.Args[0], true), x.Args[0], "expected a pure expression without permissions")
			return true
		})
	case "writePerm", "noPerm":
		return fePerm
	case "forall", "exists":
		c.open()
		defer c.close()
		for _, v := range x.Vars {
			t := c.typ(sc, v.Type)
			kids = append(kids, t)
			for _, id := range v.Names {
				c.define(sc, id, &feEntity{kind: "bound", typ: t, ghost: true})
			}
		}
		triggers, _ := x.Extra.([][]ast.Expr)
		for _, t := range triggers {
			ts := c.exprs(sc, t, nil)
			kids = append(kids, ts...)
			if feWorst(ts...) == nil {
				for _, e := range t {
					if !c.pure(e, false) {
						c.report(e.Pos(), "expected a pure expression")
						kids = append(kids, feInvalid)
					}
				}
			}
		}
		kids = append(kids, c.expr(sc, x.Args[0], nil))
		return done(c.typeOf(x.Args[0]), func() bool {
			if x.Op == "exists" {
				isBool(x.Args[0])
			}
			return c.assertion(x.Args[0])
		})
	case "let":
		c.open()
		defer c.close()
		names, values := x.Extra.([]*ast.Ident), x.Args[:len(x.Args)-1]
		if len(names) != len(values) {
			c.refuse(x.Pos(), "a let with several results of one expression")
			return feUnknown
		}
		for i := range names {
			kids = append(kids, c.expr(sc, values[i], feInt))
		}
		c.declare(sc, names, values, kids, nil)
		body := x.Args[len(x.Args)-1]
		kids = append(kids, c.expr(sc, body, nil))
		return done(c.typeOf(body), func() bool {
			for _, e := range values {
				check(c.pure(e, true), e, "expected a pure expression without permissions")
			}
			check(c.pure(body, false), body, "expected a pure expression")
			return true
		})
	}
	if x.Extra != nil {
		// A literal, a match or a use of a specification: the names inside do not mean
		// what they mean outside, so the handler types the parts itself. What it
		// leaves out is found by separate, which refuses what was not read.
		if t, ok := c.rule(sc, stem, "", x); ok {
			return t
		}
		c.refuse(x.Pos(), "%s has no rule", stem)
		return feUnknown
	}
	if x.Type != nil {
		kids = append(kids, c.typ(sc, x.Type))
	}
	for i, a := range x.Args {
		if id, ok := feUnparen(a).(*ast.Ident); ok && id.Name == "_" && x.Op == "acc" && i == 1 {
			c.types[id], c.within[id] = fePerm, true // a wildcard amount
			kids = append(kids, fePerm)
			continue
		}
		here := c.ghost
		c.ghost = here || x.Op == "unfolding" && i == 0
		kids = append(kids, c.expr(sc, a, nil))
		c.ghost = here
	}
	if bad := feWorst(kids...); bad != nil {
		return bad
	}
	kind := ""
	if len(kids) != 0 {
		kind = c.kindOf(kids[0])
	}
	if t, ok := c.rule(sc, stem, kind, x); ok {
		return t
	}
	c.refuse(x.Pos(), "%s has no rule for %s", stem, kind)
	return feUnknown
}

func feWorstOr(t *feType) *feType {
	if t == nil {
		return feUnknown
	}
	return t
}

// ---- labels

func (c *feCheck) collectLabels(b *ast.BlockStmt) {
	c.f.feWalk(b, func(n ast.Node) bool {
		if l, ok := n.(*ast.LabeledStmt); ok {
			c.labels[l.Label.Name]++
		}
		if f, ok := n.(*feForm); ok && f.Op == "func" {
			return false
		}
		return true
	})
}

func (c *feCheck) label(id *ast.Ident) bool {
	switch c.labels[id.Name] {
	case 0:
		c.report(id.Pos(), "got unknown label %s", id.Name)
	case 1:
		return true
	default:
		c.report(id.Pos(), "got duplicate label %s", id.Name)
	}
	return false
}

// ---- statements

// block checks a list of statements. All of them are checked, also after one
// with an error.
func (c *feCheck) block(sc *feScope, b *ast.BlockStmt, scope bool) bool {
	if scope {
		c.open()
		defer c.close()
	}
	c.valid[b] = c.list(sc, b.List)
	return c.valid[b]
}

func (c *feCheck) list(sc *feScope, list []ast.Stmt) bool {
	ok := true
	for _, s := range list {
		ok = c.statement(sc, s) && ok
	}
	return ok
}

func (c *feCheck) statement(sc *feScope, s ast.Stmt) bool {
	had := len(c.issues)
	c.within[s] = c.ghost
	ok := c.stmt(sc, s)
	c.valid[s] = ok && had == len(c.issues)
	return c.valid[s]
}

// stmt is false if a child has an error. An error of its own shows in issues.
func (c *feCheck) stmt(sc *feScope, s ast.Stmt) bool {
	good := func(ts ...*feType) bool { return feWorst(ts...) == nil }
	switch x := s.(type) {
	case *ast.EmptyStmt:
		return true
	case *ast.BlockStmt:
		return c.block(sc, x, true)
	case *ast.LabeledStmt:
		label := ""
		if _, loop := x.Stmt.(*ast.ForStmt); loop {
			label = x.Label.Name
		}
		ok := c.label(x.Label)
		c.pending = label
		return c.statement(sc, x.Stmt) && ok
	case *ast.DeclStmt:
		g := x.Decl.(*ast.GenDecl)
		if g.Tok != token.VAR {
			c.refuse(x.Pos(), "a local %s", g.Tok)
			return false
		}
		ok := true
		for _, sp := range g.Specs {
			ok = c.variables(sc, sp.(*ast.ValueSpec)) && ok
		}
		return ok
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE {
			return c.short(sc, x)
		}
		// The variables come first, since they are the context of the values.
		var left, right []*feType
		for _, l := range x.Lhs {
			if id, ok := feUnparen(l).(*ast.Ident); ok && id.Name == "_" && x.Tok == token.ASSIGN {
				left = append(left, nil)
				continue
			}
			left = append(left, c.expr(sc, l, nil))
		}
		for i, r := range x.Rhs {
			want := feInt
			if len(left) == len(x.Rhs) && left[i] != nil {
				want = left[i]
			}
			right = append(right, c.expr(sc, r, want))
		}
		for i, l := range x.Lhs {
			if left[i] != nil {
				continue
			}
			// _ has the type of its value.
			switch several := feMulti(feFirst(right)); {
			case len(x.Rhs) == len(x.Lhs):
				left[i] = right[i]
			case len(x.Rhs) == 1 && i < len(several):
				left[i] = several[i]
			default:
				if good(right...) && len(x.Rhs) == 1 {
					c.report(x.Pos(), "one value for %d variables", len(x.Lhs))
				} else if good(right...) {
					c.refuse(x.Pos(), "%d values for %d variables", len(x.Rhs), len(x.Lhs))
				}
				return false
			}
			c.types[feUnparen(l)] = left[i]
		}
		if !good(append(left, right...)...) {
			return false
		}
		var value ast.Expr
		if x.Tok != token.ASSIGN {
			value = x.Rhs[0]
		}
		c.guarded(x.Pos(), func() *feType {
			c.assigned(x.Pos(), x.Tok, x.Lhs, value, left, right)
			return feNoResult
		})
		return true
	case *ast.IncDecStmt:
		t := c.expr(sc, x.X, nil)
		if !good(t) {
			return false
		}
		tok := token.ADD_ASSIGN
		if x.Tok == token.DEC {
			tok = token.SUB_ASSIGN
		}
		c.assigned(x.Pos(), tok, []ast.Expr{x.X}, nil, []*feType{t}, nil)
		return true
	case *ast.ExprStmt:
		t := c.expr(sc, x.X, feInt)
		if !good(t) {
			return false
		}
		e := feUnparen(x.X)
		if f, ok := e.(*feForm); ok && f.Op == "reveal" {
			e = f.Args[0]
		} else if ok && f.Op == "as" { // a closure call, which its rule has checked
			return true
		}
		call, ok := e.(*ast.CallExpr)
		if ok = ok && (c.callee(call) != nil || feExprStem(call) == "call:close"); !ok {
			if u, receive := e.(*ast.UnaryExpr); !receive || u.Op != token.ARROW {
				c.report(x.Pos(), "this expression is not executable")
			}
		}
		return true
	case *ast.IfStmt:
		return c.ifs(sc, x)
	case *ast.ForStmt:
		return c.loop(sc, x)
	case *ast.ReturnStmt:
		return c.returns(sc, x)
	case *ast.BranchStmt:
		return c.branch(x)
	case *feStmt:
		return c.special(sc, x)
	}
	key := feStmtKey(s)
	f := feStmts[key]
	if f == nil {
		c.refuse(s.Pos(), "%s has no rule", key)
		return false
	}
	c.guarded(s.Pos(), func() *feType { f(c, sc, s); return feNoResult })
	return true
}

func feFirst(ts []*feType) *feType {
	if len(ts) == 0 {
		return nil
	}
	return ts[0]
}

func (c *feCheck) variables(sc *feScope, x *ast.ValueSpec) bool {
	var typ, want *feType // without a type, a constant stays untyped
	if x.Type != nil {
		typ = c.typ(sc, x.Type)
		want = typ
	}
	right := c.exprs(sc, x.Values, want)
	c.declare(sc, x.Names, x.Values, right, typ)
	ok := feWorst(right...) == nil && (typ == nil || !feBad(typ))
	if c.valid[x] = ok; !ok {
		return false
	}
	if typ == nil {
		c.assignable(x.Pos(), right, x.Names)
		return true
	}
	if n := len(x.Names); len(right) != 0 && n != len(right) {
		c.refuse(x.Pos(), "variables of one type with another number of values")
	}
	for _, r := range right {
		if !feAssignable(r, typ) {
			c.report(x.Pos(), "%s is not assignable to %s", r, typ)
		}
	}
	return true
}

// declare gives new variables their entities. The type of one without a type of
// its own is the one of its value.
func (c *feCheck) declare(sc *feScope, names []*ast.Ident, values []ast.Expr, right []*feType, typ *feType) {
	for i, id := range names {
		n := &feEntity{kind: "var", typ: typ, ghost: c.ghost, shared: c.f.shared[id]}
		switch {
		case len(names) == len(values):
			n.from = values[i]
			if typ == nil {
				n.typ = feInvalid
				if t := feSingle(right[i]); t != nil {
					n.typ = t
				}
			}
		case len(values) == 1:
			n.from, n.index = values[0], i
			if typ == nil {
				n.typ = feInvalid
				if ts := feMulti(right[0]); i < len(ts) {
					n.typ = ts[i]
				}
			}
		case typ == nil:
			n.typ = feInvalid
		}
		c.define(sc, id, n)
	}
}

func (c *feCheck) assignable(at token.Pos, right []*feType, names []*ast.Ident) {
	var left []*feType
	for _, id := range names {
		t := c.uses[id].typ
		if feBad(t) {
			t = feInvalid
		}
		left = append(left, t)
	}
	if !feAssignableAll(right, left) {
		c.report(at, "the values are not assignable to the variables")
	}
}

// short is :=. A name that this scope already has is assigned to.
func (c *feCheck) short(sc *feScope, x *ast.AssignStmt) bool {
	right := make([]*feType, len(x.Rhs))
	var fresh []*ast.Ident
	for i, r := range x.Rhs {
		want := feInt
		if len(x.Lhs) == len(x.Rhs) {
			id := x.Lhs[i].(*ast.Ident)
			if had := c.env.names[id.Name]; had != nil && id.Name != "_" && had.typ != nil {
				want = had.typ
			}
		}
		right[i] = c.expr(sc, r, want)
	}
	names := make([]*ast.Ident, len(x.Lhs))
	for i, l := range x.Lhs {
		id := l.(*ast.Ident)
		names[i] = id
		if had := c.env.names[id.Name]; had != nil {
			c.uses[id] = had
			if had.kind == "multiple" {
				c.report(id.Pos(), "got duplicate identifier %s", id.Name)
				return false
			}
			continue
		}
		fresh = append(fresh, id)
	}
	for i, id := range names {
		if slices.Contains(fresh, id) {
			one, value := []*ast.Ident{id}, x.Rhs
			if len(x.Lhs) == len(x.Rhs) {
				c.declare(sc, one, value[i:i+1], right[i:i+1], nil)
				continue
			}
			n := &feEntity{kind: "var", typ: feInvalid, ghost: c.ghost, shared: c.f.shared[id]}
			if len(value) == 1 {
				n.from, n.index = value[0], i
				if ts := feMulti(right[0]); i < len(ts) {
					n.typ = ts[i]
				}
			}
			c.define(sc, id, n)
		}
	}
	if feWorst(right...) != nil {
		return false
	}
	c.assignable(x.Pos(), right, names)
	return true
}
