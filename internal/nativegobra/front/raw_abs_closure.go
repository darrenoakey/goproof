package front

import (
	"go/ast"
	"go/token"
	"slices"
	"strconv"
)

// Typing of function literals, calls with a specification, c implements f, and
// proofs of it. docs/parity-lanes/abstraction/CLOSURES.md names the upstream rules.
// None of this is lowered yet, so a file with a closure can get type errors but no
// other verdict.
//
// The handlers type the parts themselves: the names in a literal, a specification
// and a proof do not mean what they mean outside.

func init() {
	feAddTyping("abstraction", feTyping{
		Exprs: map[string]func(*feCheck, *feScope, ast.Expr) *feType{
			"form:func": absLiteral, "form:as": absCallAs, "form:implements": absImplements,
		},
		Stmts: map[string]func(*feCheck, *feScope, ast.Stmt){"stmt:proof": absClosureProof},
	})
}

// absLit is a literal that was checked. Its name, if any, is declared by n.
type absLit struct {
	form *feForm
	n    *feEntity
}

// absSpecInstance is what a specification f{p} means, for the lowering. params
// has the value for each fixed parameter of f, by its index.
type absSpecInstance struct {
	n      *feEntity
	params map[int]ast.Expr
	rest   []int // the parameters that are left, in order
	typ    *feType
}

// absClosureCheck is one proof, for the ghost separation in absLast.
type absClosureCheck struct {
	spec absSpecInstance
	call ast.Expr // the first call in the proof
}

func absLiteral(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	lit, spec, s := x.Extra.(*feClosure), c.f.specs[x], absTypes(c)
	if spec == nil || spec.trusted || spec.mayInit || spec.opensInv || spec.atomic || spec.backend {
		c.refuse(x.Pos(), "a function literal with a special specification")
		return feUnknown
	}
	decl := &ast.FuncDecl{Name: &ast.Ident{NamePos: x.Pos(), Name: "(literal)"}, Type: lit.typ, Body: lit.body}
	c.f.specs[decl] = spec
	n := &feEntity{kind: "closure", id: decl.Name, fn: decl, spec: spec, ghost: c.ghost}
	c.uses[decl.Name] = n
	had := len(c.issues)
	sig := c.signature(n)
	if lit.name != nil {
		c.define(sc, lit.name, n) // seen in the literal, and after it
	}
	s.lits = append(s.lits, absLit{x, n})

	labels, loops, pre, ghost := c.labels, c.loops, c.pre, c.ghost
	c.labels, c.loops, c.pre = map[string]int{}, nil, false
	defer func() { c.labels, c.loops, c.pre, c.ghost = labels, loops, pre, ghost }()
	inner := &feScope{fn: decl}
	ok := !feBad(sig)
	absScope(c, inner, []*ast.FieldList{lit.typ.Params, lit.typ.Results}, []string{"param", "result"}, c.ghost, func(fields bool) {
		for _, q := range spec.clauses {
			if q.kind == "requires" && absOuterResult(c, q.expr, x) {
				c.refuse(q.expr.Pos(), "a result of the enclosing function in the requires of a literal")
			}
		}
		ok = c.specification(inner, spec) && fields && ok
		c.collectLabels(lit.body)
		ok = c.block(inner, lit.body, false) && ok
	})
	// The names of a literal must differ from those around it, see uniqueLocals.
	c.locals[sc.fn] = append(c.locals[sc.fn], c.locals[decl]...)
	delete(c.locals, decl)
	if !ok || had != len(c.issues) {
		return feInvalid
	}
	for _, id := range c.captured(x) {
		if !c.uses[id].shared {
			c.report(id.Pos(), "%s is captured by a closure, so it must be shared", id.Name)
		}
	}
	feParams(lit.typ.Params, func(f *ast.Field, _ *ast.Ident) {
		if _, variadic := f.Type.(*ast.Ellipsis); variadic {
			c.refuse(f.Pos(), "a variadic function literal")
		}
	})
	if spec.opaque {
		c.report(x.Pos(), "opaque function literals are not yet supported")
	}
	if had != len(c.issues) {
		return feInvalid
	}
	return sig
}

// captured is the first use of each variable that a literal takes from outside.
func (c *feCheck) captured(lit *feForm) (out []*ast.Ident) {
	seen := map[*feEntity]bool{}
	c.f.feWalk(lit, func(m ast.Node) bool {
		id, ok := m.(*ast.Ident)
		if !ok {
			return true
		}
		n := c.uses[id]
		if n == nil || !n.variable() || seen[n] || n.id.Pos() >= lit.Pos() && n.id.Pos() < lit.End() {
			return true
		}
		seen[n] = true
		out = append(out, id)
		return true
	})
	return out
}

// absOuterResult reports whether e names a result that is declared outside lit.
// The core would report it as a result of the literal.
func absOuterResult(c *feCheck, e ast.Expr, lit *feForm) bool {
	found := false
	c.f.feWalk(e, func(m ast.Node) bool {
		if id, ok := m.(*ast.Ident); ok {
			n := c.lookup(id.Name)
			found = found || n != nil && n.kind == "result" && !(n.id.Pos() >= lit.Pos() && n.id.Pos() < lit.End())
		}
		return !found
	})
	return found
}

// absSpec types f{p}. bad is nil if it is well-defined.
func absSpec(c *feCheck, sc *feScope, use *feSpecUse) (out absSpecInstance, bad *feType) {
	old := c.ghost
	c.ghost = true
	defer func() { c.ghost = old }()
	at := use.fn.Pos()
	id, ok := use.fn.(*ast.Ident)
	if !ok {
		c.refuse(at, "a specification from another package")
		return out, feUnknown
	}
	n := c.lookup(id.Name)
	if n == nil || n.kind == "multiple" {
		return out, c.named(sc, id) // reports it
	}
	if n.kind != "func" && n.kind != "closure" {
		c.uses[id], c.types[id] = n, feInvalid
		c.report(at, "%s does not identify a function or a function literal", id.Name)
		return out, feInvalid
	}
	env := c.env
	if n.kind == "func" {
		c.env = nil // its types mean what they mean at the package's level
	}
	sig := c.signature(n)
	c.env = env
	s := absTypes(c)
	s.specs[id] = true
	c.uses[id], c.types[id] = n, sig
	if feBad(sig) {
		return out, sig
	}

	var names []*ast.Ident
	feParams(n.fn.Type.Params, func(_ *ast.Field, id *ast.Ident) { names = append(names, id) })
	out = absSpecInstance{n: n, params: map[int]ast.Expr{}}
	had := len(c.issues)
	keyed := 0
	index := make([]int, len(use.params))
	values := make([]ast.Expr, len(use.params))
	for i, p := range use.params {
		index[i], values[i] = i, p
		if kv, ok := p.(*ast.KeyValueExpr); ok {
			keyed++
			key, _ := kv.Key.(*ast.Ident)
			index[i] = slices.IndexFunc(names, func(id *ast.Ident) bool { return id != nil && key != nil && id.Name == key.Name })
			values[i] = kv.Value
			if key == nil {
				c.refuse(kv.Pos(), "this key in a specification")
				return out, feUnknown
			}
			if index[i] >= 0 {
				c.uses[key] = &feEntity{kind: "param", id: key, typ: sig.Args[index[i]], ghost: true}
				c.types[key] = sig.Args[index[i]]
			}
		}
	}
	var types []*feType
	for i, v := range values {
		var want *feType
		if index[i] >= 0 && index[i] < len(sig.Args) {
			want = sig.Args[index[i]]
		}
		types = append(types, c.expr(sc, v, want))
	}
	if bad := feWorst(types...); bad != nil {
		return out, bad
	}
	if n.kind == "closure" && len(values) != 0 {
		for _, l := range s.lits {
			if l.n == n && len(c.captured(l.form)) != 0 {
				c.report(at, "%s captures variables, so it has no specification with parameters", id.Name)
				return out, feInvalid
			}
		}
	}
	switch {
	case len(values) > len(sig.Args):
		c.report(at, "the specification has more parameters than %s", id.Name)
	case keyed != 0 && keyed != len(values):
		c.report(at, "a specification with and without names for its parameters")
	default:
		for i, v := range values {
			switch _, twice := out.params[index[i]]; {
			case index[i] < 0:
				c.report(use.params[i].Pos(), "%s has no parameter of this name", id.Name)
			case twice:
				c.report(use.params[i].Pos(), "duplicate parameter key")
			case !feAssignable(types[i], sig.Args[index[i]]):
				c.report(v.Pos(), "%s is not assignable to %s", types[i], sig.Args[index[i]])
			default:
				out.params[index[i]] = v
			}
			if keyed != 0 && !c.pure(v, true) {
				c.report(v.Pos(), "expected a pure expression without permissions")
			}
		}
	}
	if had != len(c.issues) {
		return out, feInvalid
	}
	out.typ = &feType{Kind: "func", Elem: sig.Elem}
	for i, t := range sig.Args {
		if _, fixed := out.params[i]; !fixed {
			out.rest, out.typ.Args = append(out.rest, i), append(out.typ.Args, t)
		}
	}
	return out, nil
}

// absMatches is wellDefIfClosureMatchesSpec.
func absMatches(c *feCheck, closure ast.Expr, t *feType, use *feSpecUse, spec absSpecInstance) bool {
	switch {
	case t.Kind != "func":
		c.report(closure.Pos(), "expected function type, but got %s", t)
	case !feSame(t, spec.typ):
		c.report(use.fn.Pos(), "expected type %s, but the specification has type %s", t, spec.typ)
	default:
		return true
	}
	return false
}

// absCallAs types c(a) as f{p}.
func absCallAs(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	call, use := x.Args[0].(*ast.CallExpr), x.Extra.(*feSpecUse)
	if call.Ellipsis.IsValid() || c.isType(call.Fun) || feExprStem(call) != "call" {
		c.refuse(x.Pos(), "this call with a specification")
		return feUnknown
	}
	t := c.expr(sc, call.Fun, nil)
	spec, bad := absSpec(c, sc, use)
	var args []*feType
	for i, a := range call.Args {
		var want *feType
		if t.Kind == "func" && i < len(t.Args) {
			want = t.Args[i]
		}
		args = append(args, c.expr(sc, a, want))
	}
	if worst := feWorst(append(args, t)...); worst != nil || bad != nil {
		if worst == feUnknown || bad == feUnknown {
			return feUnknown
		}
		return feInvalid
	}
	ok := absMatches(c, call.Fun, t, use, spec)
	if t.Kind == "func" && len(args)+len(t.Args) != 0 && !feAssignableAll(args, t.Args) {
		c.report(call.Fun.Pos(), "the arguments are not assignable to the parameters of the closure")
		ok = false
	}
	if !ok {
		return feInvalid
	}
	c.types[call] = t.Elem
	c.record(x, spec)
	return t.Elem
}

// absImplements types c implements f{p}.
func absImplements(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*feForm)
	if _, bad := absClosureImplements(c, sc, x, x.Args[0], x.Extra.(*feSpecUse)); bad != nil {
		return bad
	}
	return feBool
}

func absClosureImplements(c *feCheck, sc *feScope, n ast.Node, closure ast.Expr, use *feSpecUse) (absSpecInstance, *feType) {
	old := c.ghost
	c.ghost = true
	defer func() { c.ghost = old }()
	t := c.expr(sc, closure, nil)
	spec, bad := absSpec(c, sc, use)
	if worst := feWorst(t); worst != nil {
		return spec, worst
	} else if bad != nil {
		return spec, bad
	}
	ok := true
	if !c.pure(closure, true) {
		c.report(closure.Pos(), "expected a pure expression without permissions")
		ok = false
	}
	if !absMatches(c, closure, t, use, spec) || !ok {
		return spec, feInvalid
	}
	c.record(n, spec)
	return spec, nil
}

// absClosureProof is wellDefClosureImplProof. The parameters and results of the
// specified function have their names in the body.
func absClosureProof(c *feCheck, sc *feScope, st ast.Stmt) {
	x := st.(*feStmt)
	closure, use, body := x.Args[0], x.Extra.(*feSpecUse), x.Body[0].(*ast.BlockStmt)
	spec, bad := absClosureImplements(c, sc, x, closure, use)
	if bad == feUnknown {
		c.refuse(x.Pos(), "a proof of this specification")
		return
	}
	if bad != nil {
		// What the names in the body mean is not known then.
		c.refuse(x.Pos(), "a proof of an ill-formed specification")
		return
	}
	fn := spec.n.fn
	var params, results []string
	named := true
	decl := &ast.FuncDecl{Name: &ast.Ident{NamePos: x.Pos(), Name: "(proof)"}, Type: fn.Type, Body: body}
	inner := &feScope{fn: decl}
	had := len(c.issues)
	c.open()
	field := func(kind string, t *feType, f *ast.Field, id *ast.Ident) {
		if id == nil || id.Name == "_" {
			return
		}
		own := &ast.Ident{NamePos: id.NamePos, Name: id.Name}
		c.define(inner, own, &feEntity{kind: kind, typ: t, ghost: c.f.ghost[f]})
	}
	sig, i := c.signature(spec.n), 0
	feParams(fn.Type.Params, func(f *ast.Field, id *ast.Ident) {
		if _, fixed := spec.params[i]; !fixed {
			named = named && id != nil && id.Name != "_"
			if id != nil {
				params = append(params, id.Name)
			}
		}
		field("param", sig.Args[i], f, id)
		i++
	})
	count := 0
	feParams(fn.Type.Results, func(f *ast.Field, id *ast.Ident) {
		t := sig.Elem
		if t.Kind == "tuple" {
			t = t.Args[count]
		}
		count++
		if id != nil && id.Name != "_" {
			results = append(results, id.Name)
		}
		field("result", t, f, id)
	})
	ok := c.block(inner, body, true)
	own := c.env.names
	c.close()
	c.locals[sc.fn] = append(c.locals[sc.fn], c.locals[decl]...)
	delete(c.locals, decl)
	if !ok || had != len(c.issues) {
		return
	}

	unsure := false // some call has a base that cannot be compared with the closure
	isCall := func(e ast.Expr) bool {
		call, ok := absCallIn(e)
		if !ok || len(call.Args) != len(params) {
			return false
		}
		for i, a := range call.Args {
			if id, ok := feUnparen(a).(*ast.Ident); !ok || id.Name != params[i] {
				return false
			}
		}
		same, known := absSameTree(call.Fun, closure)
		unsure = unsure || !known
		return same
	}
	switch feUnparen(closure).(type) {
	case *ast.Ident, *ast.SelectorExpr:
	default:
		c.refuse(closure.Pos(), "a proof about this expression")
		return
	}
	if _, known := absSameTree(closure, closure); !known {
		c.refuse(closure.Pos(), "a proof about this expression")
		return
	}
	hidden, sure := absHidden(c, closure, own)
	if !sure {
		c.refuse(closure.Pos(), "a proof with a predeclared name that the specified function uses for an argument or result")
		return
	}
	first := absFirstCall(c, x)
	switch {
	case !named:
		c.report(use.fn.Pos(), "a proof needs a name for every argument")
	case hidden != nil:
		c.report(closure.Pos(), "%s is hidden by an argument or result of the specified function", hidden.Name)
	case spec.n.spec.pure:
		e, single := absSingleReturn(body)
		switch {
		case !single:
			c.report(body.Pos(), "the body of a pure proof is a single return")
		case !c.pure(e, true):
			c.report(e.Pos(), "expected a pure expression without permissions")
		case absPureShape(e, isCall):
		case unsure:
			c.refuse(e.Pos(), "a proof with a call of this expression")
		default:
			c.report(e.Pos(), "invalid return expression of an implementation proof")
		}
	default:
		shape, known := absBodyShape(body, results, count, isCall)
		if !known {
			c.refuse(body.Pos(), "an empty block in a proof")
		} else if !shape && unsure {
			c.refuse(body.Pos(), "a proof with a call of this expression")
		} else if !shape {
			c.report(body.Pos(), "invalid body of an implementation proof")
		}
	}
	if had != len(c.issues) || c.refused != nil {
		return
	}
	measured, known := absMeasured(c, first)
	if !known {
		c.refuse(x.Pos(), "a proof with this call")
		return
	}
	if len(spec.n.spec.measures) != 0 && !measured {
		c.report(x.Pos(), "the specification has a termination measure, so the call in the proof needs one")
		return
	}
	s := absTypes(c)
	s.closureProofs = append(s.closureProofs, absClosureCheck{spec, first})
}

// absHidden is a name in the closure that means something else in the proof: own has
// the names of the arguments and results there. As upstream, every identifier in the
// closure counts that has a meaning outside, also one that names a field or a method
// (StmtTyping.scala:416-431, tryLookupAt). known is false if that meaning is a
// predeclared one that is not modelled. Call it when the scope of the proof is closed.
func absHidden(c *feCheck, closure ast.Expr, own map[string]*feEntity) (out *ast.Ident, known bool) {
	known = true
	c.f.feWalk(closure, func(m ast.Node) bool {
		id, ok := m.(*ast.Ident)
		if !ok || out != nil || own[id.Name] == nil {
			return true
		}
		if c.lookup(id.Name) != nil || len(c.qualifier(id)) != 0 {
			out = id
		} else if feForeign[id.Name] {
			known = false
		}
		return true
	})
	return out, known || out != nil
}

// absCallIn is the call in c(a), in c(a) as f and in reveal c(a): upstream has one node
// for all of them, and looks at its base and arguments only (StmtTyping.scala:401).
func absCallIn(e ast.Expr) (*ast.CallExpr, bool) {
	e = feUnparen(e)
	for {
		f, ok := e.(*feForm)
		if !ok || f.Op != "as" && f.Op != "reveal" {
			break
		}
		e = feUnparen(f.Args[0])
	}
	call, ok := e.(*ast.CallExpr)
	return call, ok && !call.Ellipsis.IsValid()
}

// absSameTree compares two expressions as upstream compares them, by their trees and not
// by what they mean: S{1} differs from S{x: 1}. known is false if a part has a kind that
// is not listed here.
func absSameTree(a, b ast.Expr) (same, known bool) {
	a, b = feUnparen(a), feUnparen(b)
	if a == nil || b == nil {
		return a == b, true
	}
	if !absTreeKind(a) || !absTreeKind(b) {
		return false, false
	}
	switch a := a.(type) {
	case *ast.Ident:
		b, ok := b.(*ast.Ident)
		return ok && a.Name == b.Name, true
	case *ast.BasicLit:
		b, ok := b.(*ast.BasicLit)
		if !ok {
			return false, true
		}
		return absSameLiteral(a, b)
	case *ast.SelectorExpr:
		if b, ok := b.(*ast.SelectorExpr); ok && a.Sel.Name == b.Sel.Name {
			return absSameTree(a.X, b.X)
		}
	case *ast.StarExpr:
		if b, ok := b.(*ast.StarExpr); ok {
			return absSameTree(a.X, b.X)
		}
	case *ast.UnaryExpr:
		if b, ok := b.(*ast.UnaryExpr); ok && a.Op == b.Op {
			return absSameTree(a.X, b.X)
		}
	case *ast.KeyValueExpr:
		if b, ok := b.(*ast.KeyValueExpr); ok {
			return absSameTrees([]ast.Expr{a.Key, a.Value}, []ast.Expr{b.Key, b.Value})
		}
	case *ast.CompositeLit:
		if b, ok := b.(*ast.CompositeLit); ok {
			return absSameTrees(append([]ast.Expr{a.Type}, a.Elts...), append([]ast.Expr{b.Type}, b.Elts...))
		}
	}
	return false, true
}

// absSameTrees compares two lists. One part that differs is enough, whatever is not
// known of the others.
func absSameTrees(as, bs []ast.Expr) (same, known bool) {
	if len(as) != len(bs) {
		return false, true
	}
	known = true
	for i := range as {
		is, sure := absSameTree(as[i], bs[i])
		if sure && !is {
			return false, true
		}
		known = known && sure
	}
	return known, known
}

// absTreeKind reports whether absSameTree compares this kind of node.
func absTreeKind(e ast.Expr) bool {
	switch e.(type) {
	case *ast.Ident, *ast.BasicLit, *ast.SelectorExpr, *ast.StarExpr, *ast.UnaryExpr, *ast.KeyValueExpr, *ast.CompositeLit:
		return true
	}
	return false
}

// absSameLiteral compares two literals. Upstream keeps the value, and of an integer the
// base too (Ast.scala:423), so two ways to write one value are left open.
func absSameLiteral(a, b *ast.BasicLit) (same, known bool) {
	if a.Kind == b.Kind && a.Value == b.Value {
		return true, true
	}
	if x, y := feLiteralInt(a), feLiteralInt(b); x != nil && y != nil {
		return false, x.Cmp(y) != 0
	}
	if a.Kind != b.Kind {
		return false, true
	}
	if a.Kind != token.STRING {
		return false, false
	}
	x, errX := strconv.Unquote(a.Value)
	y, errY := strconv.Unquote(b.Value)
	return false, errX == nil && errY == nil && x != y
}

// absFirstCall is closureImplProofCallAttr: the first call in the proof, in the
// closure and in statements before the intended one too.
func absFirstCall(c *feCheck, x *feStmt) (out ast.Expr) {
	c.f.feWalk(x, func(m ast.Node) bool {
		switch m := m.(type) {
		case *feForm:
			if m.Op == "as" && out == nil {
				out = m
			}
		case *ast.CallExpr:
			if c.callee(m) != nil && out == nil {
				out = m
			}
		}
		return out == nil
	})
	return out
}

// absMeasured reports whether what a call refers to has a termination measure.
func absMeasured(c *feCheck, e ast.Expr) (measured, known bool) {
	switch x := e.(type) {
	case *feForm:
		spec, ok := c.meaning[x].(absSpecInstance)
		return ok && len(spec.n.spec.measures) != 0, ok
	case *ast.CallExpr:
		n := c.callee(x)
		return len(n.spec.measures) != 0, true
	}
	return false, false
}

func absSingleReturn(body *ast.BlockStmt) (ast.Expr, bool) {
	list := absNonEmpty(body.List)
	if len(list) != 1 {
		return nil, false
	}
	r, ok := list[0].(*ast.ReturnStmt)
	if !ok || len(r.Results) != 1 {
		return nil, false
	}
	return r.Results[0], true
}

func absNonEmpty(list []ast.Stmt) []ast.Stmt {
	return slices.DeleteFunc(slices.Clone(list), func(s ast.Stmt) bool { _, empty := s.(*ast.EmptyStmt); return empty })
}

// absPureShape is pureImplementationProofHasRightShape.
func absPureShape(e ast.Expr, isCall func(ast.Expr) bool) bool {
	for {
		f, ok := feUnparen(e).(*feForm)
		if !ok || f.Op != "unfolding" && f.Op != "asserting" {
			return isCall(e)
		}
		e = f.Args[1]
	}
}

// absBodyShape is implementationProofBodyHasRightShape. results has the names of
// the count results, without those that have none. known is false for an empty
// block, on which upstream fails.
func absBodyShape(body *ast.BlockStmt, results []string, count int, isCall func(ast.Expr) bool) (right, known bool) {
	var stmts []ast.Stmt
	known = true
	var flat func(list []ast.Stmt)
	flat = func(list []ast.Stmt) {
		list = absNonEmpty(list)
		known = known && len(list) != 0
		for _, s := range list {
			if b, ok := s.(*ast.BlockStmt); ok {
				flat(b.List)
				continue
			}
			stmts = append(stmts, s)
		}
	}
	if flat(body.List); !known {
		return false, false
	}
	areResults := func(es []ast.Expr) bool {
		return len(es) == len(results) && !slices.ContainsFunc(es, func(e ast.Expr) bool {
			id, ok := feUnparen(e).(*ast.Ident)
			return !ok || !slices.Contains(results, id.Name) || results[slices.Index(es, e)] != id.Name
		})
	}
	calls := 0
	for i, s := range stmts {
		switch x := s.(type) {
		case *feStmt:
			switch x.Op {
			case "fold", "unfold", "assert", "refute":
				continue
			}
			return false, true
		case *ast.AssignStmt:
			if x.Tok != token.ASSIGN || len(x.Rhs) != 1 || !isCall(x.Rhs[0]) || !areResults(x.Lhs) {
				return false, true
			}
			calls++
		case *ast.ExprStmt:
			if count != 0 || !isCall(x.X) {
				return false, true
			}
			calls++
		case *ast.ReturnStmt:
			if i != len(stmts)-1 {
				return false, true
			}
			switch {
			case len(x.Results) == 0:
			case count != 0 && len(x.Results) == 1 && isCall(x.Results[0]):
				calls++
			case count != 0 && len(results) == count && areResults(x.Results):
			default:
				return false, true
			}
		default:
			return false, true
		}
	}
	return calls == 1, true
}

// absClosures runs after everything else: the ghost separation of proofs, and the
// names of literals that are used as values.
func absClosures(c *feCheck) {
	s := absTypes(c)
	sep := &feSeparation{c, map[ast.Node]bool{}, map[*ast.IfStmt]bool{}}
	for _, p := range s.closureProofs {
		call, _ := absCallIn(p.call)
		if sep.exprGhost(call.Fun) {
			continue
		}
		wantArgs, wantResults := absGhosts(c, p.spec)
		var args, results []bool
		if f, ok := p.call.(*feForm); ok {
			args, results = absGhosts(c, c.meaning[f].(absSpecInstance))
		} else if n := c.callee(call); n.kind == "func" && !n.ghost {
			args, results = absGhosts(c, absSpecInstance{n: n})
		} else {
			c.refuse(p.call.Pos(), "a proof that calls a method or a ghost function")
			continue
		}
		if !slices.Equal(args, wantArgs) || !slices.Equal(results, wantResults) {
			c.report(p.call.Pos(), "the ghostness of arguments and results of the specification and the call does not match")
		}
	}
	for _, l := range s.lits {
		if l.n.id == l.n.fn.Name {
			continue // it has no name
		}
		c.f.feWalk(c.f.file, func(m ast.Node) bool {
			id, ok := m.(*ast.Ident)
			if !ok || c.uses[id] != l.n || id == l.n.id || s.specs[id] || absInnermost(s, id) == l.n {
				return true
			}
			if len(c.issues) != 0 {
				c.refuse(id.Pos(), "the name of a function literal as a value, together with other errors")
				return false
			}
			c.report(id.Pos(), "expected a valid operand, but got the name of a function literal")
			return true
		})
	}
}

// absGhosts tells which open parameters and which results are declared ghost.
func absGhosts(c *feCheck, spec absSpecInstance) (args, results []bool) {
	i := 0
	feParams(spec.n.fn.Type.Params, func(f *ast.Field, _ *ast.Ident) {
		if _, fixed := spec.params[i]; !fixed {
			args = append(args, c.f.ghost[f])
		}
		i++
	})
	feParams(spec.n.fn.Type.Results, func(f *ast.Field, _ *ast.Ident) { results = append(results, c.f.ghost[f]) })
	return args, results
}

// absInnermost is the literal that id stands directly in, or nil.
func absInnermost(s *absTyped, id *ast.Ident) (out *feEntity) {
	size := token.Pos(0)
	for _, l := range s.lits {
		if from, to := l.form.Pos(), l.form.End(); id.Pos() >= from && id.Pos() < to && (out == nil || to-from < size) {
			out, size = l.n, to-from
		}
	}
	return out
}
