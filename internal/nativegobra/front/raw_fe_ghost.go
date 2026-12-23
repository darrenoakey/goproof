package front

import (
	"go/ast"
	"go/token"
)

// Ghost separation, after typing/ghost/separation in v26.09: actual code must
// not depend on ghost code. A rule applies to a node only if the node is
// well-defined and the separation of all its children holds. Every node is
// decided once, whatever asks for it first, so the place of a node in ghost code
// is what the checker recorded in within.

type feSeparation struct {
	*feCheck
	done  map[ast.Node]bool // the separation of a node holds
	elses map[*ast.IfStmt]bool
}

// separate reports the errors of ghost separation in the whole file.
func (c *feCheck) separate() {
	s := &feSeparation{c, map[ast.Node]bool{}, map[*ast.IfStmt]bool{}}
	plain := map[*ast.Ident]bool{} // names in a place where a name is no expression
	unknown := c.f.feWalk(c.f.file, func(n ast.Node) bool {
		c.plainNames(n, plain)
		switch x := n.(type) {
		case *ast.TypeSpec:
			s.declaration(x)
		case *ast.FuncDecl:
			s.function(x)
		case *ast.ParenExpr, *ast.KeyValueExpr, *ast.Field:
		case ast.Stmt:
			s.statement(x)
		case ast.Expr:
			if _, read := c.types[x]; read {
				s.holds(x)
			} else if id, name := x.(*ast.Ident); name {
				if c.uses[id] == nil && !plain[id] {
					c.refuse(x.Pos(), "a name that the checker did not read")
				}
			} else {
				if _, sig := x.(*ast.FuncType); !sig {
					c.refuse(x.Pos(), "an expression that the checker did not read")
				}
			}
		}
		return c.refused == nil
	})
	if unknown != nil {
		c.refuse(unknown.Pos(), "this construct")
	}
}

// plainNames adds the names below n that are no expressions and that no rule has to
// read: selected members, fields and what a type or a proof declares.
func (c *feCheck) plainNames(n ast.Node, into map[*ast.Ident]bool) {
	switch x := n.(type) {
	case *ast.SelectorExpr:
		into[x.Sel] = true
	case *ast.CallExpr:
		if id, ok := feUnparen(x.Fun).(*ast.Ident); ok && feExprStem(x) != "call" {
			into[id] = true // len and its like
		}
	case *ast.CompositeLit:
		if k := feUnder(c.typeOf(x)).Kind; k == "struct" || k == "adt" {
			for _, e := range x.Elts {
				if kv, ok := e.(*ast.KeyValueExpr); ok {
					if id, ok := kv.Key.(*ast.Ident); ok {
						into[id] = true
					}
				}
			}
		}
	case *ast.Field:
		for _, id := range x.Names {
			into[id] = true
		}
	case *feMember:
		for _, a := range x.Aliases {
			into[a.name] = true
		}
	case *feForm:
		switch extra := x.Extra.(type) {
		case []feAdtClause:
			for _, k := range extra {
				into[k.name] = true
			}
		case []feDomainClause:
			for _, k := range extra {
				if k.name != nil {
					into[k.name] = true
				}
			}
		}
	}
}

// once runs the rule of a node, unless it has run. children reports whether the
// node and its children are in order; rule reports the errors.
func (s *feSeparation) once(n ast.Node, children func() bool, rule func()) bool {
	if ok, had := s.done[n]; had {
		return ok
	}
	s.done[n] = false
	if !children() {
		return false
	}
	had := len(s.issues)
	rule()
	s.done[n] = had == len(s.issues)
	return s.done[n]
}

func (s *feSeparation) error(bad bool, at token.Pos, format string, a ...any) {
	if bad {
		s.report(at, "ghost error: "+format, a...)
	}
}

// ---- classification

// feGhostType reports whether values of a type are ghost by their type alone.
func feGhostType(t *feType) bool {
	switch t.Kind {
	case "gpointer", "assertion", "ghostslice", "seq", "set", "mset", "dict", "perm":
		return true
	}
	return false
}

// typeGhost is isTypeGhost for a type expression.
func (s *feSeparation) typeGhost(e ast.Expr) bool {
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		if feBasic(x.Name) != nil && s.uses[x] == nil {
			return x.Name == "perm" || x.Name == "integer"
		}
		return s.uses[x] != nil && s.uses[x].ghost
	case *ast.SelectorExpr: // a type of another package
		if n := s.uses[x.Sel]; n != nil && n.kind == "type" {
			return n.ghost
		}
	case *ast.StarExpr:
		return s.typeGhost(x.X)
	case *ast.ArrayType:
		return s.typeGhost(x.Elt)
	case *ast.MapType:
		return s.typeGhost(x.Key) || s.typeGhost(x.Value)
	case *ast.ChanType:
		return s.typeGhost(x.Value)
	case *ast.Ellipsis:
		return s.typeGhost(x.Elt)
	case *ast.StructType, *ast.FuncType, *ast.InterfaceType:
		return false
	case *feForm:
		return true
	}
	s.refuse(e.Pos(), "whether this type is ghost")
	return false
}

func (s *feSeparation) nameGhost(id *ast.Ident) bool {
	n := s.uses[id]
	if n == nil || id.Name == "_" {
		return false
	}
	return n.ghost || n.from != nil && feGhostAt(s.resultGhost(n.from), n.index)
}

func feGhostAt(g []bool, i int) bool { return i < len(g) && g[i] }

func feAnyGhost(g []bool) bool {
	for _, x := range g {
		if x {
			return true
		}
	}
	return false
}

// feRevealed is the call in reveal f(..), and any other expression as it is.
func feRevealed(e ast.Expr) ast.Expr {
	e = feUnparen(e)
	if f, ok := e.(*feForm); ok && f.Op == "reveal" {
		return f.Args[0]
	}
	return e
}

// exprGhost is ghostExprClassification: whether erasure removes the expression.
// Of a call it says whether the callee is ghost.
func (s *feSeparation) exprGhost(e ast.Expr) bool {
	e = feRevealed(e)
	if s.asType[e] {
		return s.partGhost(e)
	}
	if f, ok := e.(*feForm); ok && f.Op != "unfolding" && f.Op != "asserting" {
		switch f.Op {
		case "func":
			return false
		case "as":
			s.refuse(e.Pos(), "whether the call of a closure is ghost")
		}
		return true
	}
	if feGhostType(s.typeOf(e)) {
		return true
	}
	switch x := e.(type) {
	case *ast.Ident:
		return s.nameGhost(x)
	case *ast.CompositeLit:
		if s.within[x] {
			return true
		}
	case *ast.CallExpr:
		if feExprStem(x) != "call" {
			break
		}
		if s.asType[feUnparen(x.Fun)] {
			return false
		}
		if n := s.callee(x); n != nil {
			return n.ghost || s.implicit(x, n)
		}
		if s.predicate(x) != nil || feUnder(s.typeOf(x.Fun)).Kind == "pred" {
			return true
		}
		s.refuse(x.Pos(), "whether this call is ghost")
		return true
	}
	return s.childGhost(e)
}

// resultGhost is ghostExprResultTyping: which of the values are ghost.
func (s *feSeparation) resultGhost(e ast.Expr) []bool {
	e = feRevealed(e)
	x, ok := e.(*ast.CallExpr)
	if !ok || feExprStem(x) != "call" || s.asType[feUnparen(x.Fun)] {
		return []bool{s.exprGhost(e)}
	}
	n := s.callee(x)
	if n == nil {
		return []bool{s.exprGhost(e)}
	}
	all := n.ghost || s.implicit(x, n)
	var out []bool
	feParams(n.fn.Type.Results, func(f *ast.Field, _ *ast.Ident) { out = append(out, all || s.f.ghost[f]) })
	return out
}

// partGhost asks for a part of a node: an expression by exprGhost, a type by the
// names in it.
func (s *feSeparation) partGhost(e ast.Expr) bool {
	e = feUnparen(e)
	if e == nil {
		return false
	}
	if !s.asType[e] {
		return s.exprGhost(e)
	}
	if id, ok := e.(*ast.Ident); ok {
		return s.uses[id] != nil && s.uses[id].ghost
	}
	return s.childGhost(e)
}

// childGhost is the negation of noGhostPropagationFromChildren.
func (s *feSeparation) childGhost(n ast.Node) bool {
	any := func(es ...ast.Expr) bool {
		for _, e := range es {
			if e != nil && s.partGhost(e) {
				return true
			}
		}
		return false
	}
	switch x := n.(type) {
	case *ast.Ident:
		return s.nameGhost(x)
	case *ast.BasicLit:
		return false
	case *ast.UnaryExpr:
		return any(x.X)
	case *ast.StarExpr:
		return any(x.X)
	case *ast.BinaryExpr:
		return any(x.X, x.Y)
	case *ast.SelectorExpr:
		return s.nameGhost(x.Sel) || any(x.X)
	case *ast.IndexExpr:
		return any(x.X, x.Index)
	case *ast.SliceExpr:
		return any(x.X, x.Low, x.High, x.Max)
	case *ast.TypeAssertExpr:
		return any(x.X, x.Type)
	case *ast.CallExpr:
		if feExprStem(x) == "call" {
			return any(x.Fun) || any(x.Args...)
		}
		return any(x.Args...)
	case *ast.CompositeLit:
		if x.Type != nil && any(x.Type) {
			return true
		}
		return s.elementGhost(x)
	case *ast.ArrayType:
		if _, open := x.Len.(*ast.Ellipsis); open {
			return any(x.Elt)
		}
		return any(x.Len, x.Elt)
	case *ast.MapType:
		return any(x.Key, x.Value)
	case *ast.ChanType:
		return any(x.Value)
	case *ast.Ellipsis:
		return any(x.Elt)
	case *ast.StructType:
		for _, f := range x.Fields.List {
			if any(f.Type) || s.f.ghost[f] && len(f.Names) != 0 {
				return true
			}
		}
		return false
	case *ast.FuncType:
		return false // parameters and results stop the search
	case *feForm:
		switch x.Op {
		case "unfolding", "asserting", "let": // proof annotations: the body only
			return any(x.Args[len(x.Args)-1])
		}
		return any(x.Args...)
	}
	s.refuse(n.Pos(), "whether this depends on ghost code")
	return true
}

func (s *feSeparation) elementGhost(x *ast.CompositeLit) bool {
	one := func(e ast.Expr) bool {
		if l, ok := e.(*ast.CompositeLit); ok && l.Type == nil {
			return s.elementGhost(l)
		}
		return s.partGhost(e)
	}
	for _, e := range x.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if one(kv.Key) || one(kv.Value) {
				return true
			}
		} else if one(e) {
			return true
		}
	}
	return false
}

// location is ghostLocationTyping: whether an assignee is ghost memory.
func (s *feSeparation) location(e ast.Expr) bool {
	switch x := feUnparen(e).(type) {
	case *ast.Ident:
		return s.nameGhost(x)
	case *ast.StarExpr:
		return feUnder(s.typeOf(x.X)).Kind == "gpointer"
	case *ast.SelectorExpr:
		if s.nameGhost(x.Sel) {
			return true
		}
		if u := feUnder(s.typeOf(x.X)); feIsPointer(u) {
			return u.Kind == "gpointer"
		}
		return s.location(x.X)
	case *ast.IndexExpr:
		u := feUnder(s.typeOf(x.X))
		if !feNilable(u) {
			return s.location(x.X)
		}
		return u.Kind == "gpointer" || u.Kind == "ghostslice"
	}
	return s.exprGhost(e)
}

// ---- calls

// matched pairs values with the places they go to. It gives, for each pair, the
// index of the place and whether the value is ghost.
func (s *feSeparation) matched(right []ast.Expr, left int, visit func(place int, ghost bool)) {
	switch {
	case len(right) == left:
		for i, e := range right {
			visit(i, feAnyGhost(s.resultGhost(e)))
		}
	case len(right) == 1 && left > 1:
		if len(feMulti(s.typeOf(right[0]))) != left {
			visit(0, feAnyGhost(s.resultGhost(right[0]))) // a variadic parameter without a value
			return
		}
		g := s.resultGhost(right[0])
		for i := range left {
			visit(i, feGhostAt(g, i))
		}
	case left > 0:
		for i, e := range right {
			visit(min(i, left-1), feAnyGhost(s.resultGhost(e)))
		}
	}
}

func (s *feSeparation) parameterGhost(n *feEntity) (out []bool) {
	feParams(n.fn.Type.Params, func(f *ast.Field, _ *ast.Ident) { out = append(out, n.ghost || s.f.ghost[f]) })
	return out
}

// implicit is isCallImplicitlyGhost: a pure function with a ghost argument for a
// parameter that is not ghost.
func (s *feSeparation) implicit(x *ast.CallExpr, n *feEntity) bool {
	return n.spec.pure && s.leaks(x, n)
}

func (s *feSeparation) leaks(x *ast.CallExpr, n *feEntity) (leak bool) {
	params := s.parameterGhost(n)
	s.matched(x.Args, len(params), func(i int, ghost bool) { leak = leak || ghost && !params[i] })
	return leak
}

// ---- rules

// holds is the separation of an expression or a type.
func (s *feSeparation) holds(e ast.Expr) bool {
	e = feUnparen(e)
	return s.once(e, func() bool {
		ok := !feBad(s.types[e])
		if f, is := e.(*feForm); is && f.Op == "func" {
			lit := f.Extra.(*feClosure)
			if !s.within[e] { // each parameter is of an actual type (GhostWellDef.scala:206)
				ok = s.signatureHolds(&ast.FuncDecl{Name: ast.NewIdent("(literal)"), Type: lit.typ}) && ok
				return s.statement(lit.body) && ok
			}
			for _, l := range []*ast.FieldList{lit.typ.Params, lit.typ.Results} {
				if l != nil {
					for _, p := range l.List {
						ok = s.holds(p.Type) && ok
					}
				}
			}
			return s.statement(lit.body) && ok
		}
		feChildren(e, func(n ast.Node) {
			ok = s.child(n) && ok
		})
		if id, name := e.(*ast.Ident); name && ok {
			ok = s.name(id)
		}
		if sel, dot := e.(*ast.SelectorExpr); dot && ok && s.uses[sel.Sel] != nil && s.uses[sel.Sel].fn != nil {
			ok = s.function(s.uses[sel.Sel].fn)
		}
		return ok
	}, func() {
		if s.asType[e] {
			s.typeRule(e)
			return
		}
		x, call := e.(*ast.CallExpr)
		if feOp(e) == "as" {
			s.refuse(e.Pos(), "ghost separation of the call of a closure")
		}
		if !call {
			if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				s.error(!s.within[e] && s.childGhost(e), e.Pos(), "found ghost child expression, but expected none")
			}
			return
		}
		switch feExprStem(x) {
		case "call:make":
			if s.within[e] {
				t := feOp(x.Args[0])
				s.error(t != "ghost slice", e.Pos(), "allocating memory with make within ghost code is forbidden")
				return
			}
			for _, a := range x.Args[1:] {
				s.error(s.childGhost(feUnparen(a)), e.Pos(), "make expressions may not contain ghost expressions")
			}
		case "call":
			n := s.callee(x)
			if s.asType[feUnparen(x.Fun)] || n == nil {
				return
			}
			s.error(s.within[e] && !s.exprGhost(e) && !s.pure(e, true), e.Pos(), "found call to non-ghost impure function in ghost code")
			at := feUnparen(x.Fun).Pos()
			if sel, ok := feUnparen(x.Fun).(*ast.SelectorExpr); ok {
				at = sel.Sel.Pos()
			}
			s.error(!n.spec.pure && s.leaks(x, n), at, "ghost cannot be assigned to non-ghost")
		}
	})
}

// child is the separation of a node below an expression. A name that the checker
// did not read, such as that of a field, has none.
func (s *feSeparation) child(n ast.Node) bool {
	switch x := n.(type) {
	case *ast.KeyValueExpr:
		value := s.child(x.Value)
		return s.child(x.Key) && value
	case *ast.Field:
		return s.child(x.Type)
	case ast.Expr:
		x = feUnparen(x)
		if _, read := s.types[x]; !read {
			_, name := x.(*ast.Ident)
			return name
		}
		return s.holds(x)
	}
	s.refuse(n.Pos(), "code inside an expression")
	return false
}

// name is idGhostSeparation: a use depends on how the name was declared.
func (s *feSeparation) name(id *ast.Ident) bool {
	n := s.uses[id]
	switch {
	case n == nil:
		return true
	case n.kind == "var" && n.from != nil:
		return s.holds(n.from)
	case n.kind == "func", n.kind == "closure":
		return s.signatureHolds(n.fn)
	}
	return true
}

func (s *feSeparation) typeRule(e ast.Expr) {
	switch x := e.(type) {
	case *ast.Ident, *ast.StarExpr, *ast.SelectorExpr, *ast.InterfaceType, *feForm:
	case *ast.StructType:
		for _, f := range x.Fields.List {
			for _, id := range f.Names {
				s.error(!s.within[e] && !s.f.ghost[f] && s.typeGhost(f.Type), id.Pos(), "expected an actual type")
			}
			if len(f.Names) == 0 && s.f.ghost[f] && !s.within[e] {
				s.refuse(f.Pos(), "a ghost embedded field") // the rule of whoever types embedding
			}
		}
	default:
		s.error(!s.within[e] && s.childGhost(e), e.Pos(), "found ghost child expression, but expected none")
	}
}

func (s *feSeparation) declaration(x *ast.TypeSpec) {
	s.once(x, func() bool { return s.valid[x] && s.holds(x.Type) }, func() {
		ghost := s.f.ghost[x]
		s.error(s.typeGhost(x.Type) && !ghost, x.Pos(), "expected an actual type")
		s.error(!s.typeGhost(x.Type) && ghost, x.Pos(), "expected a ghost type")
	})
}

// signatureHolds is the separation of all parameters and results.
func (s *feSeparation) signatureHolds(fn *ast.FuncDecl) bool {
	if !s.mine(fn.Pos()) {
		return true // checked with its own package
	}
	return s.once(fn.Type, func() bool {
		ok := true
		for _, l := range []*ast.FieldList{fn.Type.Params, fn.Type.Results} {
			if l != nil {
				for _, f := range l.List {
					ok = s.holds(f.Type) && ok
				}
			}
		}
		return ok
	}, func() {
		for _, l := range []*ast.FieldList{fn.Type.Params, fn.Type.Results} {
			feParams(l, func(f *ast.Field, id *ast.Ident) {
				at := f.Type.Pos()
				if id != nil {
					at = id.Pos()
				}
				own := s.uses[fn.Name] // nil for a function literal
				s.error((own == nil || !own.ghost) && !s.f.ghost[f] && s.typeGhost(f.Type), at, "expected an actual type")
			})
		}
	})
}

func (s *feSeparation) function(fn *ast.FuncDecl) bool {
	ok := s.signatureHolds(fn)
	if fn.Recv == nil {
		return ok
	}
	t := fn.Recv.List[0].Type
	return s.once(fn.Recv, func() bool { return s.holds(t) && !feBad(s.types[feUnparen(t)]) }, func() {
		s.error(!s.uses[fn.Name].ghost && s.typeGhost(t), t.Pos(), "expected an actual receiver type")
	}) && ok
}

func (s *feSeparation) statement(st ast.Stmt) bool {
	if i, ok := st.(*ast.IfStmt); ok {
		if next, chain := i.Else.(*ast.IfStmt); chain {
			s.elses[next] = true
		}
	}
	clause := false
	switch st.(type) {
	case *ast.CaseClause, *ast.CommClause:
		clause = true
	}
	return s.once(st, func() bool {
		if v, read := s.valid[st]; clause {
			// Its parent was checked with it.
		} else if x, chained := st.(*ast.IfStmt); chained && s.elses[x] {
			// So was this one.
		} else if !read {
			s.refuse(st.Pos(), "a statement that the checker did not read")
			return false
		} else if !v {
			return false
		}
		ok := true
		if q := s.f.specs[st]; q != nil {
			for _, k := range q.clauses {
				ok = s.child(k.expr) && ok
			}
			for _, m := range q.measures {
				for _, e := range m.tuple {
					ok = s.child(e) && ok
				}
				if m.cond != nil {
					ok = s.child(m.cond) && ok
				}
			}
		}
		var below func(n ast.Node)
		below = func(n ast.Node) {
			switch n := n.(type) {
			case ast.Stmt:
				ok = s.statement(n) && ok
			case ast.Expr:
				ok = s.child(n) && ok
			case *ast.GenDecl, *ast.ValueSpec:
				feChildren(n, below)
			default:
				s.refuse(st.Pos(), "a declaration in a statement")
			}
		}
		feChildren(st, below)
		return ok
	}, func() {
		if !clause {
			s.statementRule(st)
		}
	})
}

func (s *feSeparation) statementRule(st ast.Stmt) {
	ghost := s.within[st]
	child := func(bad bool, at token.Pos) {
		s.error(!ghost && bad, at, "found ghost child expression but expected none")
	}
	switch x := st.(type) {
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE {
			if !ghost {
				s.matched(x.Rhs, len(x.Lhs), func(i int, g bool) {
					id := x.Lhs[i].(*ast.Ident)
					s.error(g && !s.nameGhost(id), id.Pos(), "ghost cannot be assigned to non-ghost")
				})
			}
			return
		}
		s.matched(x.Rhs, len(x.Lhs), func(i int, g bool) { s.assign(x.Lhs[i], g, ghost) })
	case *ast.IncDecStmt:
		s.assign(x.X, false, ghost)
	case *ast.DeclStmt:
		for _, sp := range x.Decl.(*ast.GenDecl).Specs {
			if v, ok := sp.(*ast.ValueSpec); ok && v.Type != nil {
				s.error(!ghost && s.typeGhost(v.Type), v.Pos(), "expected an actual type")
			}
		}
	case *ast.ReturnStmt:
		if ghost || len(x.Results) == 0 {
			return
		}
		fn := s.inside[x]
		if fn == nil {
			s.refuse(x.Pos(), "a return outside a function")
			return
		}
		var at []token.Pos
		var to []bool
		feParams(fn.Type.Results, func(f *ast.Field, id *ast.Ident) {
			p := f.Type.Pos()
			if id != nil {
				p = id.Pos()
			}
			at, to = append(at, p), append(to, s.f.ghost[f])
		})
		if s.signatureHolds(fn) {
			s.matched(x.Results, len(to), func(i int, g bool) { s.error(g && !to[i], at[i], "ghost cannot be assigned to non-ghost") })
		}
	case *ast.ForStmt:
		bad := x.Cond != nil && s.childGhost(feUnparen(x.Cond)) || s.simpleGhost(x.Init) || s.simpleGhost(x.Post)
		child(bad, s.f.specs[x].pos)
	case *ast.IfStmt:
		// An else if belongs to the first if, which has the error.
		if s.elses[x] {
			return
		}
		bad := false
		for i := x; i != nil; {
			bad = bad || s.exprGhost(i.Cond)
			i, _ = i.Else.(*ast.IfStmt)
		}
		child(bad, x.Pos())
	case *ast.SwitchStmt:
		bad := x.Tag != nil && s.exprGhost(x.Tag)
		for _, b := range x.Body.List {
			for _, e := range b.(*ast.CaseClause).List {
				bad = bad || s.exprGhost(e)
			}
		}
		child(bad, x.Pos())
	case *ast.TypeSwitchStmt:
		guard, _ := flowGuard(x)
		bad := guard != nil && s.exprGhost(guard.X)
		for _, b := range x.Body.List {
			for _, e := range b.(*ast.CaseClause).List {
				bad = bad || s.partGhost(e)
			}
		}
		child(bad, x.Pos())
	case *ast.SendStmt:
		child(s.exprGhost(x.Chan) || s.exprGhost(x.Value), x.Pos())
	case *ast.GoStmt:
		child(s.exprGhost(x.Call), x.Pos())
	case *ast.DeferStmt:
		child(s.exprGhost(x.Call), x.Pos())
	case *ast.BlockStmt, *ast.EmptyStmt, *ast.ExprStmt, *ast.LabeledStmt, *ast.BranchStmt, *ast.RangeStmt:
	case *feStmt:
		if feActual[x.Op] && x.Op != "outline" && x.Op != "critical" && x.Op != "share" {
			s.refuse(x.Pos(), "ghost separation of %s", x.Op)
		}
	default:
		s.refuse(st.Pos(), "ghost separation of this statement")
	}
}

// simpleGhost asks for the children of an init or post statement.
func (s *feSeparation) simpleGhost(st ast.Stmt) bool {
	switch x := st.(type) {
	case nil:
		return false
	case *ast.AssignStmt:
		for _, e := range append(append([]ast.Expr{}, x.Lhs...), x.Rhs...) {
			if id, ok := e.(*ast.Ident); ok && s.nameGhost(id) || !ok && s.exprGhost(e) {
				return true
			}
		}
		return false
	case *ast.IncDecStmt:
		return s.exprGhost(x.X)
	case *ast.ExprStmt:
		return s.exprGhost(x.X)
	}
	s.refuse(st.Pos(), "ghost separation of this statement")
	return true
}

func (s *feSeparation) assign(left ast.Expr, value, ghost bool) {
	left = feUnparen(left)
	if ghost {
		s.error(!s.location(left), left.Pos(), "only ghost locations can be assigned to in ghost code")
		return
	}
	switch x := left.(type) {
	case *ast.StarExpr:
		s.error(value, left.Pos(), "ghost cannot be assigned to pointer")
	case *ast.IndexExpr:
		s.error(value, left.Pos(), "ghost cannot be assigned to index expressions")
		s.error(feAnyGhost(s.resultGhost(x.Index)), left.Pos(), "ghost index are not permitted in index expressions")
	case *ast.Ident:
		s.error(x.Name != "_" && value && !s.nameGhost(x), left.Pos(), "ghost cannot be assigned to non-ghost")
	case *ast.SelectorExpr:
		s.error(value && !s.location(left), left.Pos(), "ghost cannot be assigned to non-ghost location")
	default:
		s.refuse(left.Pos(), "ghost separation of this assignee")
	}
}
