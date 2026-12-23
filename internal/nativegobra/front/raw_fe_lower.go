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
	// Makes is for expressions that make memory, such as new(T), with the keys of
	// Values: a value and the state with the new cells. One runs only as the whole
	// value of an assignment to one name, or as a statement. The flow lane lifts it
	// out of larger expressions; anywhere else it stops the run.
	Makes map[string]func(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState)
	// Declares makes the memory of a variable that is declared with @ and gives its
	// reference. value is nil if there is none. One lane has it.
	Declares func(r *jumpRun, id *ast.Ident, t *feType, value ast.Expr, s jumpState) (any, jumpState)
	// Stmts runs one statement and hands on each state that follows it.
	Stmts map[string]func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState))
	// Inhale and Exhale are for assertions that are more than a condition. Exhale
	// reads values in read and takes permissions out of s.
	Inhale map[string]func(r *jumpRun, e ast.Expr, s jumpState) jumpState
	Exhale map[string]func(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool)
	// Fresh is any value of a type, Zero its zero value, both by feType.Kind.
	Fresh map[string]func(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState)
	Zero  map[string]func(r *jumpRun, t *feType) any
	// Convert gives the value for a place of another type, such as an interface, by the
	// kind of that type. The core calls it for assignments, declarations, arguments,
	// results and returns; a lane with places of its own calls r.converted.
	Convert map[string]func(r *jumpRun, v any, from, to *feType, at token.Pos) any
	// Writes names what a statement may assign. A statement without an entry
	// refuses every loop around it.
	Writes map[string]func(c *feCheck, st ast.Stmt) (names []string, known bool)

	// Several gives the two values of v, ok := e, with the keys of Values: a type
	// assertion, or an element of a map.
	Several map[string]func(r *jumpRun, e ast.Expr, s jumpState) ([]any, jumpState)
	// Through prepares a call of a method of an interface: in, in which the callee
	// starts, gets the receiver, and what is needed of it is checked. The lane adds the
	// dependencies: the contract and the proof of each implementation. One lane has it.
	Through func(r *jumpRun, x *ast.CallExpr, n *feEntity, s, in jumpState) (jumpState, bool)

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
	Makes:   map[string]func(*jumpRun, ast.Expr, jumpState) (any, jumpState){},
	Stmts:   map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){},
	Inhale:  map[string]func(*jumpRun, ast.Expr, jumpState) jumpState{},
	Exhale:  map[string]func(*jumpRun, ast.Expr, jumpState, jumpState, string, token.Position) (jumpState, bool){},
	Fresh:   map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){},
	Zero:    map[string]func(*jumpRun, *feType) any{},
	Convert: map[string]func(*jumpRun, any, *feType, *feType, token.Pos) any{},
	Several: map[string]func(*jumpRun, ast.Expr, jumpState) ([]any, jumpState){},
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
	feMerge(lane, "make", feLowerings.Makes, l.Makes)
	if l.Declares != nil {
		if feLowerings.Declares != nil {
			panic(fmt.Sprintf("native front: Declares of %s is registered already", lane))
		}
		feLowerings.Declares = l.Declares
	}
	feMerge(lane, "statement", feLowerings.Stmts, l.Stmts)
	feMerge(lane, "inhale", feLowerings.Inhale, l.Inhale)
	feMerge(lane, "exhale", feLowerings.Exhale, l.Exhale)
	feMerge(lane, "fresh", feLowerings.Fresh, l.Fresh)
	feMerge(lane, "zero", feLowerings.Zero, l.Zero)
	feMerge(lane, "convert", feLowerings.Convert, l.Convert)
	feMerge(lane, "several", feLowerings.Several, l.Several)
	if l.Through != nil {
		if feLowerings.Through != nil {
			panic(fmt.Sprintf("native front: Through of %s is registered already", lane))
		}
		feLowerings.Through = l.Through
	}
	feMerge(lane, "writes", feLowerings.Writes, l.Writes)
	feMerge(lane, "member", feLowerings.Members, l.Members)
	if l.Functions != nil {
		feLowerings.functions = append(feLowerings.functions, l.Functions)
	}
}

// feLowered is the jumpLowering of one checked file.
type feLowered struct {
	c  *feCheck
	fn *ast.FuncDecl // the function that is lowered, nil for the check of a lane
	// within has the recursive pure functions whose body is being put in.
	within map[*ast.FuncDecl]bool
}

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
func (l feLowered) constInt(e ast.Expr) *big.Int { return l.c.constInCode(e) }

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
	if k := c.memory(e); k != "" {
		return []string{k} // and no other: the name holds a reference
	}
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
		if (x.Op == token.EQL || x.Op == token.NEQ) && c.kindOf(c.typeOf(x.Y)) == "interface" {
			return first(x.Y) // the lane of interfaces converts the other side
		}
		if c.kindOf(c.typeOf(x.X)) == "nil" {
			return first(x.Y)
		}
		return first(x.X)
	case *ast.UnaryExpr:
		if lit, ok := feUnparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND {
			stem = "un:&lit" // &T{..} makes memory, &x does not; no lane's un:& gets it
			return first(lit)
		}
		if x.Op == token.AND && c.memory(x.X) != "" {
			return []string{"un:&:mem"}
		}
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
		if (x.Op == "===" || x.Op == "!==") && c.kindOf(c.typeOf(x.Args[1])) == "interface" {
			return first(x.Args[1])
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

// feScalar is "int" or "bool" for a type that the executor knows by itself. Every integer
// type is the unbounded one in Gobra: IntEncoding.scala has one Viper type for all, a
// conversion between them changes nothing, and bounds are stated and asked for only with
// --overflow, which loadSharedPackage refuses. A permission and a string are neither.
// LOWERING.md says for each caller why that is right.
func feScalar(t *feType) string {
	switch u := feUnder(feSingle(t)); {
	case u == nil:
	case feIsInt(u):
		return "int"
	case u.Kind == "bool":
		return "bool"
	}
	return ""
}

func (l feLowered) fresh(r *jumpRun, name string, typ ast.Expr, s jumpState) (jumpState, bool) {
	t := l.c.typeOf(typ)
	if feBad(t) { // the executor would go by the spelling
		r.stop(r.fail(typ.Pos(), "a type that was not checked"))
		return s, true
	}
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
	if feBad(t) {
		r.stop(r.fail(typ.Pos(), "a type that was not checked"))
		return nil, true
	}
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
	if x, ok := e.(*ast.SelectorExpr); ok && l.c.isQualifier(x.X) {
		return l.value(r, x.Sel, s)
	}
	if feBad(l.c.typeOf(e)) { // also a name, which the executor would look up
		return l.stop(r, e, "a node that was not checked", ""), true
	}
	if id, ok := feIsNil(l.c, e); ok {
		return l.nilValue(r, id), true
	}
	if _, ok := feFind(feLowerings.Makes, l.keys(e)); ok {
		return l.stop(r, e, "an allocation inside an expression", ""), true
	}
	if f, ok := feFind(feLowerings.Values, l.keys(e)); ok {
		return f(r, e, s), true
	}
	c, t := l.c, l.c.typeOf(e)
	kind := feScalar(t)
	if c.memory(e) != "" {
		return l.stop(r, e, "a shared variable", kind), true
	}
	if x, n, revealed := l.called(e); n != nil {
		want := c.context(e)
		switch {
		case !n.spec.pure:
			return l.stop(r, e, "a call that is not pure, inside an expression", kind), true
		case kind == "int" && want != nil && feScalar(want) != "int":
			return l.stop(r, e, "an integer result in the place of another type", kind), true
		}
		return l.pureCall(r, x, n, revealed, s), true
	}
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
			if f := feLowerings.Values["constant:"+c.kindOf(t)]; f != nil {
				return f(r, e, s), true
			}
			return l.stop(r, e, "this constant", kind), true
		}
		if n := c.uses[id]; n != nil && !n.variable() {
			return l.stop(r, e, "a function as a value", kind), true
		}
		return nil, false // the executor looks variables up
	}
	if kind == "" {
		// An integer in the place of a permission is none of these.
		if x, ok := e.(*feForm); ok && (x.Op == "?:" || x.Op == "old") && feScalar(t) == "" && c.kindOf(t) != "assertion" {
			return l.formValue(r, x, s, kind), true
		}
		return l.stop(r, e, fmt.Sprintf("a value of type %s", t), kind), true
	}
	if kind == "int" {
		if v := l.constInt(e); v != nil {
			return sliceInt{c: new(big.Int).Set(v)}, true
		}
	}
	switch x := e.(type) {
	case *ast.CallExpr:
		// A conversion between types with the same values here changes nothing.
		if c.asType[feUnparen(x.Fun)] && len(x.Args) == 1 && feScalar(c.typeOf(x.Args[0])) == kind {
			return r.value(x.Args[0], s), true
		}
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
		if kind == "" {
			if r.err != nil {
				return sliceFalse
			}
			if v := l.oneOf(r, c, a, b); v != nil {
				return v
			}
			return l.stop(r, x, "a choice between these values", kind)
		}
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
		if t := l.c.typeOf(x); !l.fits(x.Args[1], t) || !l.fits(x.Args[2], t) {
			return l.stop(r, x, "a choice between two types", kind) // such as p and 1/2
		}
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
		case heapSlice: // the same array, offset, length and capacity, not the elements
			b, ok := r.value(x.Args[1], s).(heapSlice)
			if !ok {
				return l.stop(r, x, x.Op, kind)
			}
			same = termBool(r.logic().Eq(a.t, b.t))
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
			if l.c.memory(id) != "" {
				return l.stop(r, x, "a let with a shared variable", kind)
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

// oneOf is a if c holds and b if not, for two values of one type that have terms, or nil.
func (l feLowered) oneOf(r *jumpRun, c sliceBool, a, b any) any {
	x, y := r.feTerm(a), r.feTerm(b)
	if x == nil || y == nil || !x.Sort().Equal(y.Sort()) {
		return nil
	}
	t := r.logic().Ite(r.boolTerm(c), x, y)
	switch a := a.(type) {
	case collValue:
		if _, ok := b.(collValue); ok {
			return collValue{t}
		}
	case thData:
		if _, ok := b.(thData); ok {
			return thData{t}
		}
	case heapPointer:
		if _, ok := b.(heapPointer); ok {
			return heapPointer{ref: HeapRef{t: t}}
		}
	case absItf:
		if _, ok := b.(absItf); ok {
			return absItf{t}
		}
	case heapSlice:
		if b, ok := b.(heapSlice); ok && a.elem.Equal(b.elem) {
			return heapSliceOf(r, t, a.elem)
		}
	}
	return nil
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
		} else if a, had := r.entry.values[id.Name]; had {
			// One builder makes one term for equal terms, so another term may differ.
			b, now := s.values[id.Name]
			if yes = yes || !now; !yes {
				first, last := r.feTerm(a), r.feTerm(b)
				yes = first == nil || first != last
			}
		} else {
			yes = true
		}
		return true
	})
	return yes
}

// makeStatement runs a statement whose one value makes memory. own is false for any
// other statement.
func (l feLowered) makeStatement(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) (own bool) {
	e, names, ok := feOneValue(st)
	if !ok || len(names) > 1 {
		return false
	}
	e = feUnparen(e)
	f, ok := feFind(feLowerings.Makes, l.keys(e))
	if !ok {
		return false
	}
	if feBad(l.c.typeOf(e)) {
		r.stop(r.fail(e.Pos(), "an allocation that was not checked"))
		return true
	}
	if r.site = ""; len(names) == 1 {
		r.site = "assignment_error"
	}
	v, s := f(r, e, s)
	if r.err != nil {
		return true
	}
	if len(names) == 1 && names[0].Name != "_" {
		v = r.converted(v, l.c.typeOf(e), l.c.variableType(names[0]), e.Pos())
		if s, ok = r.set(s, names[0].Name, v, names[0].Pos()); !ok {
			return true
		}
	}
	next(s)
	return true
}

// converted is v, a value of type from, for a place of type to. Without a rule for
// two types whose values differ in form it stops the run.
func (r *jumpRun) converted(v any, from, to *feType, at token.Pos) any {
	if r.err != nil || feSameForm(from, to) {
		return v
	}
	if !feBad(from) && !feBad(to) && feSingle(to) != nil {
		if f := feLowerings.Convert[feUnder(feSingle(to)).Kind]; f != nil {
			return f(r, v, from, to, at)
		}
	}
	r.stop(r.fail(at, "a value of type %s for a place of type %s", from, to))
	return v
}

// returnOrder refuses a return whose operand reads a result that an earlier operand is
// assigned to: Gobra assigns the results one after the other, Go all at once.
func (l feLowered) returnOrder(r *jumpRun, x *ast.ReturnStmt) bool {
	for i, e := range x.Results {
		before := r.results[:min(i, len(r.results))]
		l.c.f.feWalk(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && l.c.uses[id] != nil && l.c.uses[id].kind == "result" && slices.Contains(before, id.Name) {
				r.stop(r.fail(e.Pos(), "a return that reads a result it assigns first, where Gobra and Go differ"))
			}
			return true
		})
	}
	return r.err == nil
}

// convertStatement runs an assignment, a declaration or a return in which a value and
// its place differ in type. own is false if none does: the executor then runs it.
func (l feLowered) convertStatement(r *jumpRun, st ast.Stmt, s jumpState, loops []jumpTarget, next func(jumpState)) (own bool) {
	c := l.c
	if x, ok := st.(*ast.ReturnStmt); ok {
		fn := c.inside[x]
		if fn == nil || len(x.Results) == 0 {
			return false
		}
		var to []*feType
		feParams(fn.Type.Results, func(f *ast.Field, _ *ast.Ident) { to = append(to, c.typeOf(f.Type)) })
		if len(to) != len(x.Results) {
			return false
		}
		differ := false
		for i, e := range x.Results {
			differ = differ || !l.fits(e, to[i])
		}
		if !differ {
			return false
		}
		if !l.returnOrder(r, x) {
			return true
		}
		r.site = "assignment_error"
		var values []any
		for i, e := range x.Results {
			v := r.value(e, s)
			if !l.fits(e, to[i]) {
				v = r.converted(v, c.typeOf(e), to[i], e.Pos())
			}
			values = append(values, v)
		}
		if r.err != nil {
			return true
		}
		r.goBack(x.Pos(), values, s, loops)
		return true
	}
	e, names, ok := feOneValue(st)
	if !ok || len(names) != 1 || names[0].Name == "_" || c.memory(names[0]) != "" || l.fits(e, c.variableType(names[0])) {
		return false
	}
	r.site = "assignment_error"
	v := r.converted(r.value(e, s), c.typeOf(e), c.variableType(names[0]), e.Pos())
	if s, ok := r.set(s, names[0].Name, v, st.Pos()); ok {
		next(s)
	}
	return true
}

// severalStatement runs v, ok := e for an e that is no call. own is false for any other
// statement.
func (l feLowered) severalStatement(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) (own bool) {
	e, names, ok := feOneValue(st)
	if !ok || len(names) < 2 {
		return false
	}
	e = feUnparen(e)
	f, ok := feFind(feLowerings.Several, l.keys(e))
	if !ok {
		return false
	}
	types := feMulti(l.c.typeOf(e))
	if len(types) != len(names) {
		r.stop(r.fail(st.Pos(), "%d values for %d variables", len(types), len(names)))
		return true
	}
	r.site = "assignment_error"
	values, s := f(r, e, s)
	if r.err == nil && len(values) != len(names) {
		r.stop(r.fail(e.Pos(), "a rule gave %d values, not %d", len(values), len(names)))
	}
	for i, id := range names {
		if r.err != nil {
			return true
		}
		if id.Name == "_" {
			continue
		}
		if l.c.memory(id) != "" {
			r.stop(r.fail(id.Pos(), "one of several values that is given to the shared variable %s", id.Name))
			return true
		}
		v := r.converted(values[i], types[i], l.c.variableType(id), e.Pos())
		if s, ok = r.set(s, id.Name, v, id.Pos()); !ok {
			return true
		}
	}
	if r.err == nil {
		next(s)
	}
	return true
}

// assignPlace hands an assignment to something other than a variable to run. The
// handler reads the value itself, so one of another form than the place is converted
// first and given to it under a name that no source can have.
func (l feLowered) assignPlace(r *jumpRun, st ast.Stmt, s jumpState, run func(st ast.Stmt, in jumpState)) {
	x, ok := st.(*ast.AssignStmt)
	if !ok || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		run(st, s)
		return
	}
	e, to := x.Rhs[0], l.c.typeOf(x.Lhs[0])
	if l.fits(e, to) {
		run(st, s)
		return
	}
	if x.Tok != token.ASSIGN {
		r.stop(r.fail(st.Pos(), "%s with a value of another form than the place", x.Tok))
		return
	}
	r.site = "assignment_error"
	v := r.converted(r.value(e, s), l.c.typeOf(e), to, e.Pos())
	id := &ast.Ident{NamePos: e.Pos(), Name: "$converted"}
	in, ok := r.set(s, id.Name, v, e.Pos())
	if !ok {
		return
	}
	l.c.types[id] = to
	out := *x
	out.Rhs = []ast.Expr{id}
	run(&out, in)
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
	if plain := l.withoutOperator(st); plain != st {
		r.statement(plain, "", s, loops, next)
		return true
	}
	if l.sharedStatement(r, st, s, next) || l.callStatement(r, st, s, next) || l.makeStatement(r, st, s, next) || l.severalStatement(r, st, s, next) || l.convertStatement(r, st, s, loops, next) {
		return true
	}
	if keys := l.assignKeys(st); len(keys) != 0 {
		f, ok := feFind(feLowerings.Stmts, keys)
		if !ok {
			r.stop(r.fail(st.Pos(), "%s has no meaning in the shared executor", keys[0]))
			return true
		}
		l.assignPlace(r, st, s, func(st ast.Stmt, in jumpState) {
			f(r, st, in, func(end jumpState) { next(end.within(s)) })
		})
		return true
	}
	switch x := st.(type) {
	case *ast.ReturnStmt:
		return !l.returnOrder(r, x)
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
