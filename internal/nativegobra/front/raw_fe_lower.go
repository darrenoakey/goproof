package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"math/big"
	"slices"
)

// feLowering is what one lane adds to the executor. The keys are those of
// feTyping. A handler that cannot model its construct calls r.stop.
type feLowering struct {
	// Entry adds the store of the lane to the state a function starts in.
	Entry func(r *jumpRun, s jumpState) jumpState
	// Values gives a sliceInt, a sliceBool or a jumpValue.
	Values map[string]func(r *jumpRun, e ast.Expr, s jumpState) any
	// Stmts runs one statement and hands on each state that follows it.
	Stmts map[string]func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState))
	// Inhale and Exhale are for assertions that are more than a condition. Exhale
	// reads values in read and takes permissions out of s.
	Inhale map[string]func(r *jumpRun, e ast.Expr, s jumpState) jumpState
	Exhale map[string]func(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool)
	// Fresh is any value of a type, Zero its zero value, both by feType.Kind.
	Fresh map[string]func(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState)
	Zero  map[string]func(r *jumpRun, t *feType) any
	// Writes names what a statement may assign. A statement without an entry
	// refuses every loop around it.
	Writes map[string]func(c *feCheck, st ast.Stmt) (names []string, known bool)

	// Members names what else in a file the lane gives a meaning: a feMember.Op,
	// "interface" for interface types and "@" for shared variables. A file with
	// one that nobody names is refused, since its obligations would be missing.
	Members map[string]bool
	// Functions gives the checks that belong to no function, such as those of a
	// predicate or a generated proof, each with a name of its own. run makes a
	// new run. The lane copies the names in its deps to Function.Dependencies.
	Functions func(c *feCheck, run func() *jumpRun) ([]Function, error)
}

// feLowerings has the handlers of all lanes.
var feLowerings = struct {
	entries   []func(r *jumpRun, s jumpState) jumpState
	functions []func(c *feCheck, run func() *jumpRun) ([]Function, error)
	feLowering
}{feLowering: feLowering{
	Values:  map[string]func(*jumpRun, ast.Expr, jumpState) any{},
	Stmts:   map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){},
	Inhale:  map[string]func(*jumpRun, ast.Expr, jumpState) jumpState{},
	Exhale:  map[string]func(*jumpRun, ast.Expr, jumpState, jumpState, string, token.Position) (jumpState, bool){},
	Fresh:   map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){},
	Zero:    map[string]func(*jumpRun, *feType) any{},
	Writes:  map[string]func(*feCheck, ast.Stmt) ([]string, bool){},
	Members: map[string]bool{},
}}

func feMerge[V any](lane, space string, into, from map[string]V) {
	for k, f := range from {
		if _, had := into[k]; had {
			panic(fmt.Sprintf("native front: %s %q of %s is registered already", space, k, lane))
		}
		into[k] = f
	}
}

// feAddLowering registers the handlers of a lane. Call it from init. A key that is
// taken panics.
func feAddLowering(lane string, l feLowering) {
	if l.Entry != nil {
		feLowerings.entries = append(feLowerings.entries, l.Entry)
	}
	feMerge(lane, "value", feLowerings.Values, l.Values)
	feMerge(lane, "statement", feLowerings.Stmts, l.Stmts)
	feMerge(lane, "inhale", feLowerings.Inhale, l.Inhale)
	feMerge(lane, "exhale", feLowerings.Exhale, l.Exhale)
	feMerge(lane, "fresh", feLowerings.Fresh, l.Fresh)
	feMerge(lane, "zero", feLowerings.Zero, l.Zero)
	feMerge(lane, "writes", feLowerings.Writes, l.Writes)
	feMerge(lane, "member", feLowerings.Members, l.Members)
	if l.Functions != nil {
		feLowerings.functions = append(feLowerings.functions, l.Functions)
	}
}

// feLowered is the jumpLowering of one checked file.
type feLowered struct{ c *feCheck }

// record keeps what a typing handler found out about a node, for the lowering.
func (c *feCheck) record(n ast.Node, meaning any) { c.meaning[n] = meaning }

// resolved is what a typing handler recorded for a node, or nil.
func (r *jumpRun) resolved(n ast.Node) any {
	l, ok := r.lowering.(feLowered)
	if !ok {
		return nil
	}
	if e, is := n.(ast.Expr); is {
		n = feUnparen(e)
	}
	return l.c.meaning[n]
}

// feTyped is what the lowering of a file from the shared parser can tell about a
// node.
type feTyped interface {
	typeOf(e ast.Expr) *feType
	constInt(e ast.Expr) *big.Int
}

func (l feLowered) typeOf(e ast.Expr) *feType    { return l.c.typeOf(e) }
func (l feLowered) constInt(e ast.Expr) *big.Int { return l.c.constInt(e) }

// feTypeOf is the type that the checker gave to e. It is feUnknown for a node that
// was not checked and for a file of another loader; the caller then refuses. A
// pass that makes new nodes has to have the result checked again.
func feTypeOf(r *jumpRun, e ast.Expr) *feType {
	if t, ok := r.lowering.(feTyped); ok {
		return t.typeOf(e)
	}
	return feUnknown
}

// feConstOf is the value of a constant integer expression, or nil.
func feConstOf(r *jumpRun, e ast.Expr) *big.Int {
	if t, ok := r.lowering.(feTyped); ok {
		return t.constInt(e)
	}
	return nil
}

// keys are the keys of an expression, the most specific first.
func (l feLowered) keys(e ast.Expr) []string {
	c, stem := l.c, feExprStem(e)
	first := func(es ...ast.Expr) []string {
		if len(es) == 0 || es[0] == nil {
			return []string{stem}
		}
		return []string{stem + ":" + c.kindOf(c.typeOf(es[0])), stem}
	}
	switch x := e.(type) {
	case *ast.CallExpr:
		if stem != "call" {
			return first(x.Args...)
		}
		if c.asType[feUnparen(x.Fun)] {
			stem = "call:conversion"
			return first(x.Fun)
		}
		if c.predicate(x) != nil {
			return []string{"call:pred"}
		}
	case *ast.BinaryExpr:
		return first(x.X)
	case *ast.UnaryExpr:
		return first(x.X)
	case *ast.StarExpr:
		return first(x.X)
	case *ast.SelectorExpr:
		return first(x.X)
	case *ast.IndexExpr:
		return first(x.X)
	case *ast.SliceExpr:
		return first(x.X)
	case *ast.CompositeLit:
		return []string{stem + ":" + c.kindOf(c.typeOf(x)), stem}
	case *feForm:
		if call, ok := feUnparen(feFirstExpr(x.Args)).(*ast.CallExpr); ok && x.Op == "acc" && c.predicate(call) != nil {
			return []string{"form:acc:pred"}
		}
		return first(x.Args...)
	}
	return []string{stem}
}

func feFirstExpr(es []ast.Expr) ast.Expr {
	if len(es) == 0 {
		return nil
	}
	return es[0]
}

func feFind[V any](m map[string]V, keys []string) (found V, ok bool) {
	for _, k := range keys {
		if found, ok = m[k]; ok {
			return found, true
		}
	}
	return found, false
}

func (l feLowered) entry(r *jumpRun, s jumpState) jumpState {
	for _, f := range feLowerings.entries {
		s = f(r, s)
	}
	return s
}

// feScalar is "int" or "bool" for a type that the executor knows by itself. A sized
// integer, a permission and a string are not: arithmetic on them is other than
// that of unbounded integers.
func feScalar(t *feType) string {
	switch u := feUnder(feSingle(t)); {
	case u == nil:
	case u.Kind == "int" || u.Kind == "untypedint":
		return "int"
	case u.Kind == "bool":
		return "bool"
	}
	return ""
}

func (l feLowered) fresh(r *jumpRun, name string, typ ast.Expr, s jumpState) (jumpState, bool) {
	t := l.c.typeOf(typ)
	if k := feScalar(t); k != "" {
		return r.unknown(s, name, k), true
	}
	f := feLowerings.Fresh[l.c.kindOf(t)]
	if f == nil {
		return s, false
	}
	v, s := f(r, name, t, s)
	s, _ = r.set(s, name, v, typ.Pos())
	return s, true
}

func (l feLowered) zero(r *jumpRun, typ ast.Expr) (any, bool) {
	t := l.c.typeOf(typ)
	switch feScalar(t) {
	case "int":
		return sliceNum(0), true
	case "bool":
		return sliceFalse, true
	}
	if f := feLowerings.Zero[l.c.kindOf(t)]; f != nil {
		return f(r, t), true
	}
	return nil, false
}

// ---- values

func (l feLowered) value(r *jumpRun, e ast.Expr, s jumpState) (any, bool) {
	if r.err != nil {
		return sliceFalse, false
	}
	if _, paren := e.(*ast.ParenExpr); paren {
		return nil, false
	}
	if feBad(l.c.typeOf(e)) { // also a name, which the executor would look up
		return l.stop(r, e, "a node that was not checked", ""), true
	}
	if f, ok := feFind(feLowerings.Values, l.keys(e)); ok {
		return f(r, e, s), true
	}
	c, t := l.c, l.c.typeOf(e)
	kind := feScalar(t)
	if want := c.context(e); kind == "int" && want != nil && feScalar(want) != "int" {
		kind = "" // 1/2 as a permission is no integer division
	}
	if id, name := e.(*ast.Ident); name {
		if n := c.uses[id]; n != nil && n.kind == "const" {
			if v := c.constInt(e); v != nil && kind == "int" {
				return sliceInt{c: new(big.Int).Set(v)}, true
			}
			if b, ok := c.constBool(e); ok && kind == "bool" {
				return map[bool]sliceBool{true: sliceTrue, false: sliceFalse}[b], true
			}
			return l.stop(r, e, "this constant", kind), true
		}
		if n := c.uses[id]; n != nil && !n.variable() {
			return l.stop(r, e, "a function as a value", kind), true
		}
		return nil, false // the executor looks variables up
	}
	if kind == "" {
		return l.stop(r, e, fmt.Sprintf("a value of type %s", t), kind), true
	}
	if kind == "int" {
		if v := c.constInt(e); v != nil {
			return sliceInt{c: new(big.Int).Set(v)}, true
		}
	}
	switch x := e.(type) {
	case *ast.BinaryExpr:
		// The right side has a value only if the left side leaves it to it.
		switch x.Op {
		case token.LAND:
			a := r.bool(x.X, s)
			return sliceAll(a, r.bool(x.Y, s.knowing(a))), true
		case token.LOR:
			a := r.bool(x.X, s)
			return sliceAny(a, r.bool(x.Y, s.knowing(sliceNot(a)))), true
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
			return nil, false
		}
	case *ast.UnaryExpr:
		switch x.Op {
		case token.NOT, token.SUB:
			return nil, false
		case token.ADD:
			return r.int(x.X, s), true
		}
	case *feForm:
		return l.formValue(r, x, s, kind), true
	}
	return l.stop(r, e, feExprStem(e), kind), true
}

// stop refuses the function and gives a value for the caller to go on with.
func (l feLowered) stop(r *jumpRun, e ast.Expr, what, kind string) any {
	r.stop(r.fail(e.Pos(), "%s has no meaning in the shared executor", what))
	if kind == "int" {
		return sliceNum(0)
	}
	return sliceFalse
}

func (l feLowered) formValue(r *jumpRun, x *feForm, s jumpState, kind string) any {
	either := func(c sliceBool, a, b any) any {
		if p, ok := a.(sliceBool); ok {
			q, ok := b.(sliceBool)
			if !ok {
				return l.stop(r, x, "a choice between two kinds", kind)
			}
			return sliceAny(sliceAll(c, p), sliceAll(sliceNot(c), q))
		}
		p, ok1 := a.(sliceInt)
		q, ok2 := b.(sliceInt)
		if !ok1 || !ok2 {
			return l.stop(r, x, "a choice between these values", kind)
		}
		// A name that is one or the other: the definition holds in every execution.
		v := r.terms.fresh("(choice)")
		r.meaning[v.names()[0]] = sliceAny(sliceAll(c, sliceRel("eq", v, p)), sliceAll(sliceNot(c), sliceRel("eq", v, q)))
		return v
	}
	switch x.Op {
	case "==>":
		a := r.bool(x.Args[0], s)
		if a.op == "false" {
			return sliceTrue
		}
		return sliceImplies(a, r.bool(x.Args[1], s.knowing(a)))
	case "?:":
		c := r.bool(x.Args[0], s)
		switch c.op {
		case "true":
			return r.value(x.Args[1], s)
		case "false":
			return r.value(x.Args[2], s)
		}
		return either(c, r.value(x.Args[1], s.knowing(c)), r.value(x.Args[2], s.knowing(sliceNot(c))))
	case "===", "!==":
		var same sliceBool
		switch a := r.value(x.Args[0], s).(type) {
		case sliceInt:
			same = sliceRel("eq", a, r.int(x.Args[1], s))
		case sliceBool:
			b := r.bool(x.Args[1], s)
			same = sliceAny(sliceAll(a, b), sliceAll(sliceNot(a), sliceNot(b)))
		default:
			return l.stop(r, x, x.Op, kind)
		}
		if x.Op == "!==" {
			return sliceNot(same)
		}
		return same
	case "let":
		names, inner := x.Extra.([]*ast.Ident), s
		for i, id := range names {
			if id.Name == "_" {
				r.value(x.Args[i], s)
				continue
			}
			var ok bool
			if inner, ok = r.set(inner, id.Name, r.value(x.Args[i], s), id.Pos()); !ok {
				return l.stop(r, x, "this let", kind)
			}
		}
		return r.value(x.Args[len(x.Args)-1], inner)
	case "old":
		if label, _ := x.Extra.(*ast.Ident); label != nil {
			break
		}
		if l.changed(r, x.Args[0], s) {
			return l.stop(r, x, "old of a parameter that was assigned to", kind)
		}
		before := s // old is about the heap; variables keep their value
		before.stores = r.entry.stores
		return r.value(x.Args[0], before)
	}
	return l.stop(r, x, x.Op, kind)
}

// feSameLinear reports whether two conditions are the same linear condition. With a
// term in either, the answer is no.
func feSameLinear(a, b sliceBool) bool {
	if a.op != b.op || a.term != nil || b.term != nil || len(a.args) != len(b.args) {
		return false
	}
	switch a.op {
	case "true", "false":
		return true
	case "eq", "ne", "le":
		return sliceRel("eq", a.x, b.x).op == "true"
	case "and", "or":
		for i := range a.args {
			if !feSameLinear(a.args[i], b.args[i]) {
				return false
			}
		}
		return true
	}
	return false
}

// changed reports whether e names a parameter that has not its first value.
func (l feLowered) changed(r *jumpRun, e ast.Expr, s jumpState) (yes bool) {
	l.c.f.feWalk(e, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok || l.c.uses[id] == nil || l.c.uses[id].kind != "param" {
			return true
		}
		if a, had := r.entry.ints[id.Name]; had {
			b, now := s.ints[id.Name]
			yes = yes || !now || sliceRel("eq", a, b).op != "true"
		} else if a, had := r.entry.bools[id.Name]; had {
			b, now := s.bools[id.Name]
			yes = yes || !now || !feSameLinear(a, b)
		} else {
			yes = true
		}
		return true
	})
	return yes
}

// ---- assertions

func (l feLowered) inhale(r *jumpRun, e ast.Expr, s jumpState) (jumpState, bool) {
	e = feUnparen(e)
	if f, ok := feFind(feLowerings.Inhale, l.keys(e)); ok {
		return f(r, e, s), true
	}
	if feScalar(l.c.typeOf(e)) == "bool" {
		return s, false
	}
	one := func(e ast.Expr, s jumpState) jumpState {
		if out, own := l.inhale(r, e, s); own {
			return out
		}
		return s.knowing(r.bool(e, s))
	}
	if x, ok := e.(*ast.BinaryExpr); ok && x.Op == token.LAND {
		return one(x.Y, one(x.X, s)), true
	}
	if x, ok := e.(*feForm); ok && x.Op == "==>" {
		switch c := r.bool(x.Args[0], s); c.op {
		case "true":
			return one(x.Args[1], s), true
		case "false":
			return s, true
		}
	}
	l.stop(r, e, "this assertion", "bool")
	return s, true
}

func (l feLowered) exhale(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool, bool) {
	e = feUnparen(e)
	if f, ok := feFind(feLowerings.Exhale, l.keys(e)); ok {
		out, ok := f(r, e, read, s, reason, at)
		return out, ok, true
	}
	if feScalar(l.c.typeOf(e)) == "bool" {
		return s, false, false
	}
	one := func(e ast.Expr, read, s jumpState) (jumpState, bool) {
		if out, ok, own := l.exhale(r, e, read, s, reason, at); own {
			return out, ok
		}
		return r.check(s, r.bool(e, read), reason, at)
	}
	if x, ok := e.(*ast.BinaryExpr); ok && x.Op == token.LAND {
		out, ok := one(x.X, read, s)
		if !ok {
			return out, false, true
		}
		read.facts = out.facts // what held on the left is known on the right
		out, ok = one(x.Y, read, out)
		return out, ok, true
	}
	if x, ok := e.(*feForm); ok && x.Op == "==>" {
		switch c := r.bool(x.Args[0], read); c.op {
		case "true":
			out, ok := one(x.Args[1], read, s)
			return out, ok, true
		case "false":
			return s, true, true
		}
	}
	l.stop(r, e, "this assertion", "bool")
	return s, false, true
}

// ---- statements

func (l feLowered) statement(r *jumpRun, st ast.Stmt, s jumpState, loops []jumpTarget, next func(jumpState)) bool {
	if f := feLowerings.Stmts[feStmtKey(st)]; f != nil {
		f(r, st, s, next)
		return true
	}
	if keys := l.assignKeys(st); len(keys) != 0 {
		f, ok := feFind(feLowerings.Stmts, keys)
		if !ok {
			r.stop(r.fail(st.Pos(), "%s has no meaning in the shared executor", keys[0]))
			return true
		}
		f(r, st, s, next)
		return true
	}
	switch x := st.(type) {
	case *ast.ReturnStmt:
		// Gobra assigns the results one after the other, Go all at once.
		for i, e := range x.Results {
			l.c.f.feWalk(e, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && l.c.uses[id] != nil && l.c.uses[id].kind == "result" {
					for _, name := range r.results[:min(i, len(r.results))] {
						if name == id.Name {
							r.stop(r.fail(e.Pos(), "a return that reads a result it assigns first, where Gobra and Go differ"))
						}
					}
				}
				return true
			})
		}
		return r.err != nil
	case *feStmt:
		switch x.Op {
		case "ghost":
			r.statement(x.Body[0], "", s, loops, next)
			return true
		case "assert":
			q := jumpClause{kind: "assert", pos: r.at(x.Pos()), parts: x.Args}
			if out, ok := r.demand(q, s.stores, s, "assertion"); ok {
				out.stores = s.stores // an assert gives nothing away
				next(out)
			}
			return true
		}
		r.stop(r.fail(x.Pos(), "%s has no meaning in the shared executor", x.Op))
		return true
	}
	return false
}

// refutes has every refute statement of a body, also where no path leads.
func (l feLowered) refutes(fn *ast.FuncDecl) (out []token.Position) {
	if fn.Body == nil {
		return nil
	}
	l.c.f.feWalk(fn.Body, func(n ast.Node) bool {
		if x, ok := n.(*feStmt); ok && x.Op == "refute" {
			out = append(out, l.c.f.at(x.Pos()))
		}
		f, ok := n.(*feForm)
		return !ok || f.Op != "func"
	})
	return out
}

// writes is complete or not known. A call of a declared function cannot reach a
// variable of its caller; one of a closure can.
func (l feLowered) writes(n ast.Node) (names []string, known bool) {
	known = true
	if u := l.c.f.feWalk(n, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				name, ok := l.c.assignedVariable(e)
				if names = append(names, name); !ok {
					known = false
				}
			}
		case *ast.IncDecStmt:
			name, ok := l.c.assignedVariable(x.X)
			names, known = append(names, name), known && ok
		case *ast.ReturnStmt:
			fn := l.c.inside[x]
			known = known && fn != nil
			if fn != nil && len(x.Results) != 0 {
				i := 0
				feParams(fn.Type.Results, func(_ *ast.Field, id *ast.Ident) {
					name := fmt.Sprintf("$result%d", i)
					if id != nil && id.Name != "_" {
						name = id.Name
					}
					names = append(names, name)
					i++
				})
			}
		case *ast.CallExpr:
			if feExprStem(x) == "call" && !l.c.asType[feUnparen(x.Fun)] && l.c.callee(x) == nil && l.c.predicate(x) == nil {
				known = false
			}
		case *feForm:
			if x.Op == "as" || x.Op == "func" {
				known = false
			}
		case *feStmt:
			switch x.Op {
			case "ghost", "assert", ":|":
				return true
			}
			f := feLowerings.Writes[feStmtKey(x)]
			if f == nil {
				known = false
				return false
			}
			more, ok := f(l.c, x)
			names, known = append(names, more...), known && ok
			return false
		case *ast.RangeStmt, *ast.GoStmt, *ast.DeferStmt, *ast.SelectStmt, *ast.TypeSwitchStmt:
			known = false
		}
		return true
	}); u != nil {
		known = false
	}
	return slices.DeleteFunc(names, func(n string) bool { return n == "" || n == "_" }), known
}
