package front

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

const (
	maxPaths = 256
	maxSteps = 8192
	maxGoals = 8192
)

type state struct {
	path     *Expr
	values   map[types.Object]*Expr
	deferred []deferredCall
	// premises, when set, collects call-site postconditions established
	// inside one expression evaluation so later goals in it may use them.
	premises *[]*Expr
}

type lowerer struct {
	rawChecked        bool
	rawBooleanControl bool
	arrays            map[types.Object][]*Expr
	inlineActive      map[*types.Func]bool
	// records maps a record variable to its per-field terms.
	records  map[types.Object]map[types.Object]*Expr
	intWidth int
	fset     *token.FileSet
	info     *types.Info
	function Function
	entry    map[types.Object]*Expr
	results  *types.Tuple
	ensures  []clause
	asserts  map[*ast.EmptyStmt]clause
	loops    map[*ast.ForStmt]loopSpec
	steps    int
	fresh    int
	// Fresh loop-head inputs, and a memo of terms that depend on them.
	havoc         map[*Expr]bool
	abstract      map[*Expr]bool
	calls         *callCatalog
	callerHasLoop bool
	dependencies  map[string]bool
	rawDeferLines map[int]token.Pos

	// mathematical lowers executable integers as unbounded (Viper Int)
	// values with exact arithmetic and no overflow obligations.
	mathematical bool
	// headCut is set while lowering the body and post statement of a raw
	// checked loop whose guard holds exact arithmetic; goals recorded then are
	// Gobra loop-head obligations.
	headCut bool
}

func lowerFunction(calls *callCatalog, info *types.Info, fn *ast.FuncDecl, asserts map[*ast.EmptyStmt]clause, loops map[*ast.ForStmt]loopSpec, intWidth int) (Function, error) {
	l := lowerer{intWidth: intWidth, fset: calls.fset, info: info, entry: make(map[types.Object]*Expr), asserts: asserts, loops: loops,
		havoc: make(map[*Expr]bool), abstract: make(map[*Expr]bool), calls: calls, dependencies: make(map[string]bool)}
	p := l.position(fn.Pos())
	name := fn.Name.Name
	if fn.Recv != nil {
		if id, ok := fn.Recv.List[0].Type.(*ast.Ident); ok {
			name = id.Name + "." + fn.Name.Name
		}
	}
	l.function = Function{Name: name, Position: p}
	if fn.Body == nil || fn.Type.TypeParams != nil || fn.Name.Name == "init" || fn.Name.Name == "_" {
		return Function{}, unsupported(p, "only ordinary, non-generic, body-bearing functions are supported")
	}
	if fn.Recv != nil && (calls.defs[info.Defs[fn.Name].(*types.Func)].raw == nil || !calls.defs[info.Defs[fn.Name].(*types.Func)].raw.checkedInteger) {
		return Function{}, unsupported(p, "methods are supported only in checked raw source")
	}
	if fn.Recv != nil {
		// A method is verified as a function whose leading inputs are the
		// value receiver's fields. Its name is the method for diagnostics.
		if fn.Recv.NumFields() != 1 || fn.Recv.List[0].Names == nil {
			return Function{}, unsupported(p, "raw method requires one named value receiver")
		}
	}
	obj := info.Defs[fn.Name].(*types.Func)
	d := calls.defs[obj]
	raw := d.raw
	l.rawChecked = raw != nil && raw.checkedInteger
	l.rawBooleanControl = raw != nil && !raw.checkedInteger && !raw.mathematical
	l.mathematical = raw != nil && raw.mathematical
	l.function.Mathematical = l.mathematical
	if raw != nil {
		l.rawDeferLines = make(map[int]token.Pos)
	}
	l.function.RawPureBoolean = raw != nil && raw.pureBoolean
	l.callerHasLoop = d.hasLoop
	sig := obj.Type().(*types.Signature)
	if sig.Variadic() {
		return Function{}, unsupported(p, "function must be nonvariadic with scalar results")
	}
	if fn.Recv != nil {
		v := sig.Recv()
		if v == nil || v.Name() == "" || v.Name() == "_" {
			return Function{}, unsupported(p, "raw method requires one named value receiver")
		}
		if values, accepted := l.recordInput(v); accepted {
			l.function.Inputs = append(l.function.Inputs, values...)
		} else {
			return Function{}, unsupported(p, "unsupported receiver %q of type %v", v.Name(), v.Type())
		}
	}
	for i := 0; i < sig.Params().Len(); i++ {
		v := sig.Params().At(i)
		s, ok := scalarWidth(v.Type(), l.intWidth)
		if !ok && (l.rawChecked || l.mathematical) && v.Name() != "" && v.Name() != "_" {
			if arr, accepted := l.arrayInput(v); accepted {
				l.function.Inputs = append(l.function.Inputs, arr...)
				continue
			}
			if values, accepted := l.recordInput(v); l.rawChecked && accepted {
				l.function.Inputs = append(l.function.Inputs, values...)
				continue
			}
		}
		if !ok || v.Name() == "_" || v.Name() == "" {
			return Function{}, unsupported(p, "unsupported parameter %q of type %v", v.Name(), v.Type())
		}
		e := term("var", s)
		e.Name = v.Name()
		e.MathInt = l.mathematical && s.width != 0
		l.entry[v] = e
		l.function.Inputs = append(l.function.Inputs, e)
	}
	initial := state{path: truth(true), values: maps.Clone(l.entry)}
	l.results = sig.Results()
	for i := 0; i < l.results.Len(); i++ {
		v := l.results.At(i)
		s, ok := scalarWidth(v.Type(), l.intWidth)
		if !ok || v.Name() == "_" || (v.Name() == "" && !l.rawChecked && !l.mathematical && !l.function.RawPureBoolean) {
			return Function{}, unsupported(p, "unsupported result %q of type %v; scalar named results required", v.Name(), v.Type())
		}
		initial.values[v] = term("const", s)
	}
	requires, ensures, err := calls.clauses(d, sig.Params())
	if err != nil {
		return Function{}, err
	}
	l.ensures = ensures
	for _, c := range requires {
		// A method's declared precondition may read its receiver's fields;
		// they are bound to the receiver's fresh field inputs.
		ev := evaluation{intWidth: l.intWidth, rawChecked: l.rawChecked, info: c.info, values: l.entry, records: l.records, mathematical: l.mathematical, arrays: l.arrays, logical: true, position: func(token.Pos) token.Position { return c.pos }}
		e, err := ev.expr(c.expr, initial.path)
		if err != nil {
			return Function{}, err
		}
		l.function.Assumptions = append(l.function.Assumptions, e)
	}
	remaining, err := l.block(fn.Body.List, []state{initial})
	if err != nil {
		return Function{}, err
	}
	if l.results.Len() == 0 {
		for _, s := range remaining {
			if err := l.returnStmt(&ast.ReturnStmt{Return: fn.Body.Rbrace}, s); err != nil {
				return Function{}, err
			}
		}
		remaining = nil
	}
	if raw != nil && len(l.function.Goals) == 0 {
		return Function{}, unsupported(p, "raw function has no verification conditions")
	}
	if len(remaining) != 0 || len(l.function.Goals) == 0 {
		return Function{}, unsupported(p, "not all paths end at a checked return")
	}
	l.function.Dependencies = slices.Sorted(maps.Keys(l.dependencies))
	return l.function, nil
}

func (l *lowerer) position(p token.Pos) token.Position { return l.fset.PositionFor(p, false) }

func (l *lowerer) evaluation(s state) evaluation {
	return l.evaluationRecording(s, l.goal)
}

// evaluationRecording evaluates an expression whose obligations are recorded
// through record. Each evaluation has its own premise accumulator.
func (l *lowerer) evaluationRecording(s state, record func(path *Expr, goal Goal) error) evaluation {
	var assumed []*Expr
	return evaluation{intWidth: l.intWidth, info: l.info, values: s.values, rawChecked: l.rawChecked, mathematical: l.mathematical, arrays: l.arrays, records: l.records, path: s.path, position: l.position, record: record, assumed: &assumed,
		methodCall: func(call *ast.CallExpr, path *Expr) (*Expr, error) {
			sub := s
			sub.path = path
			sub.premises = &assumed
			return l.methodCall(call, &sub)
		}}
}

func (l *lowerer) goal(path *Expr, goal Goal) error {
	if len(l.function.Goals) >= maxGoals {
		return unsupported(goal.Position, "verification goal limit exceeded")
	}
	goal.Condition = implies(path, goal.Condition)
	goal.Abstract = l.dependsOnHavoc(goal.Condition)
	// Stamp loop-head provenance where the goal is created (raw checked loop
	// body/post only); it is never inferred from terms the exit path shares.
	goal.LoopHeadCut = l.headCut
	l.function.Goals = append(l.function.Goals, goal)
	return nil
}

func (l *lowerer) block(stmts []ast.Stmt, paths []state) ([]state, error) {
	for _, stmt := range stmts {
		if len(paths) == 0 {
			return nil, unsupported(l.position(stmt.Pos()), "statement after terminating paths is unsupported")
		}
		var next []state
		for _, s := range paths {
			after, err := l.statement(stmt, s)
			if err != nil {
				return nil, err
			}
			next = append(next, after...)
			if len(next) > maxPaths {
				return nil, unsupported(l.position(stmt.Pos()), "verification path limit exceeded")
			}
		}
		paths = next
	}
	return paths, nil
}

func (l *lowerer) statement(stmt ast.Stmt, s state) ([]state, error) {
	pos := l.position(stmt.Pos())
	l.steps++
	if l.steps > maxSteps {
		return nil, unsupported(pos, "verification statement limit exceeded")
	}
	ev := l.evaluation(s)
	switch x := stmt.(type) {
	case *ast.EmptyStmt:
		if c, ok := l.asserts[x]; ok {
			ev := evaluation{intWidth: l.intWidth, info: c.info, values: s.values, position: func(token.Pos) token.Position { return c.pos }, record: l.goal, logical: true}
			cond, err := ev.expr(c.expr, s.path)
			if err != nil {
				return nil, err
			}
			if err := l.goal(s.path, Goal{Condition: cond, Reason: "assertion", Position: c.pos}); err != nil {
				return nil, err
			}
			// Later goals may rely on this fact only on this path. Its
			// well-definedness and truth have preceding goals of their own.
			s.path = and(s.path, cond)
		}
	case *ast.DeferStmt:
		if err := l.registerDefer(x, &s); err != nil {
			return nil, err
		}
	case *ast.ExprStmt:
		call, ok := ast.Unparen(x.X).(*ast.CallExpr)
		if !ok {
			return nil, unsupported(pos, "unsupported statement %T", stmt)
		}
		if _, isSel := call.Fun.(*ast.SelectorExpr); isSel && l.rawChecked && !l.info.Types[call.Fun].IsType() {
			// A discarded method result: receiver and argument obligations
			// are recorded in source order; nothing about the result is used.
			if _, err := l.methodCall(call, &s); err != nil {
				return nil, err
			}
			break
		}
		id, ok := call.Fun.(*ast.Ident)
		if !ok {
			return nil, unsupported(pos, "unsupported statement %T", stmt)
		}
		fn, _ := l.info.Uses[id].(*types.Func)
		def := l.calls.defs[fn]
		if def == nil || def.raw == nil {
			return nil, unsupported(pos, "unsupported statement: only a local raw function result may be discarded")
		}
		if !def.raw.pureBoolean && l.rawChecked {
			// An ordinary checked call statement: argument obligations and
			// the callee precondition are still checked in order; only the
			// (unused) result is dropped. The callee body is proved as a
			// dependency, never trusted.
			if _, err := l.call(call, &s); err != nil {
				return nil, err
			}
			break
		}
		if !def.raw.pureBoolean {
			return nil, unsupported(pos, "unsupported statement: only raw pure Boolean results may be discarded")
		}
		value, err := l.call(call, &s)
		if err != nil {
			return nil, err
		}
		if err := l.goal(s.path, Goal{Condition: boolean("eq", value, value), Reason: "discarded pure result defined", Position: pos}); err != nil {
			return nil, err
		}
	case *ast.BlockStmt:
		return l.block(x.List, []state{s})
	case *ast.IfStmt:
		if x.Init != nil {
			after, err := l.statement(x.Init, s)
			if err != nil {
				return nil, err
			}
			if len(after) != 1 {
				return nil, unsupported(pos, "if initializer must produce one path")
			}
			s = after[0]
		}
		cond, err := l.evaluation(s).expr(x.Cond, s.path)
		if err != nil {
			return nil, err
		}
		then := state{path: and(s.path, cond), values: maps.Clone(s.values), deferred: s.deferred}
		other := state{path: and(s.path, not(cond)), values: s.values, deferred: s.deferred}
		after, err := l.block(x.Body.List, []state{then})
		if err != nil {
			return nil, err
		}
		if x.Else == nil {
			return append(after, other), nil
		}
		fallback, err := l.statement(x.Else, other)
		if err != nil {
			return nil, err
		}
		return append(after, fallback...), nil
	case *ast.ReturnStmt:
		return nil, l.returnStmt(x, s)
	case *ast.ForStmt:
		if l.rawBooleanControl {
			return l.statelessTransferLoop(x, s)
		}
		return l.loop(x, s)
	case *ast.AssignStmt:
		if err := l.assign(x, &s); err != nil {
			return nil, err
		}
	case *ast.IncDecStmt:
		v, err := l.target(x.X, false, s)
		if err != nil {
			return nil, err
		}
		a := s.values[v]
		one := term("const", a.shape())
		one.Bits = 1
		op := "add"
		if x.Tok == token.DEC {
			op = "sub"
		}
		if err := ev.check(s.path, op, x.TokPos, a, one); err != nil {
			return nil, err
		}
		next := term(op, a.shape(), a, one)
		next.Exact = l.mathematical
		s.values[v] = next
	case *ast.DeclStmt:
		d, ok := x.Decl.(*ast.GenDecl)
		if !ok || d.Tok != token.VAR {
			return nil, unsupported(pos, "only local var declarations are supported")
		}
		for _, spec := range d.Specs {
			v := spec.(*ast.ValueSpec)
			if err := l.bind(v.Names, v.Values, s); err != nil {
				return nil, err
			}
		}
	default:
		return nil, unsupported(pos, "unsupported statement %T", stmt)
	}
	return []state{s}, nil
}

func (l *lowerer) returnStmt(x *ast.ReturnStmt, s state) error {
	if len(x.Results) != 0 && len(x.Results) != l.results.Len() {
		return unsupported(l.position(x.Pos()), "tuple-producing return expressions are unsupported")
	}
	post := maps.Clone(l.entry)
	ev := l.evaluation(s)
	for i := 0; i < l.results.Len(); i++ {
		v := l.results.At(i)
		value := s.values[v]
		if len(x.Results) != 0 {
			e, err := l.statementValue(x.Results[i], &s, ev, len(x.Results) == 1)
			if err != nil {
				return err
			}
			value = e
		}
		want, _ := scalarWidth(v.Type(), l.intWidth)
		if value.shape() != want {
			return unsupported(l.position(x.Pos()), "return value shape mismatch")
		}
		if l.function.HasModularMethods {
			// A modular caller has a default postcondition at every return,
			// as an ordinary checked function with an empty ensures has.
			// It is a real checked obligation of the caller on the path
			// extended by its callees' postconditions; it is discharged
			// vacuously if that context is inconsistent, which the callee's
			// own postcondition proof reports.
			if err := l.goal(s.path, Goal{Condition: truth(true), Reason: "default postcondition", Position: l.position(x.Pos())}); err != nil {
				return err
			}
		}
		if l.function.RawPureBoolean && len(l.ensures) == 0 {
			// Its return is a checked, total Boolean term, not a guessed
			// value. Nonvacuity is still checked before this obligation.
			if err := l.goal(s.path, Goal{Condition: boolean("eq", value, value), Reason: "pure return defined", Position: l.position(x.Pos())}); err != nil {
				return err
			}
		}
		post[v] = value
	}
	if err := l.runDeferred(&s); err != nil {
		return err
	}
	for _, c := range l.ensures {
		ev := evaluation{intWidth: l.intWidth, rawChecked: l.rawChecked, info: c.info, values: post, records: l.records, mathematical: l.mathematical, arrays: l.arrays, position: func(token.Pos) token.Position { return c.pos }, record: l.goal, logical: true}
		cond, err := ev.expr(c.expr, s.path)
		if err != nil {
			return err
		}
		if err := l.goal(s.path, Goal{Condition: cond, Reason: "postcondition", Position: c.pos}); err != nil {
			return err
		}
	}
	return nil
}

func (l *lowerer) target(e ast.Expr, define bool, s state) (types.Object, error) {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil, unsupported(l.position(e.Pos()), "only nonblank scalar variable targets are supported")
	}
	if define {
		if v := l.info.Defs[id]; v != nil {
			return v, nil
		}
	}
	v := l.info.Uses[id]
	if s.values[v] == nil {
		return nil, unsupported(l.position(e.Pos()), "unsupported assignment to %q", id.Name)
	}
	return v, nil
}

func (l *lowerer) bind(names []*ast.Ident, exprs []ast.Expr, s state) error {
	if len(exprs) != 0 && len(names) != len(exprs) {
		return unsupported(l.position(names[0].Pos()), "tuple-producing declaration expressions are unsupported")
	}
	evs := l.evaluation(s)
	values := make([]*Expr, len(names))
	objs := make([]types.Object, len(names))
	for i, id := range names {
		v, err := l.target(id, true, s)
		if err != nil {
			return err
		}
		objs[i] = v
		want, ok := scalarWidth(v.Type(), l.intWidth)
		if !ok {
			if l.rawChecked && len(exprs) != 0 {
				if accepted, err := l.bindRecord(id, v, exprs[i], evs, s); err != nil || accepted {
					return err
				}
			}
			return unsupported(l.position(id.Pos()), "non-scalar local %q", id.Name)
		}
		if len(exprs) == 0 {
			values[i] = term("const", want)
		} else {
			values[i], err = evs.expr(exprs[i], s.path)
			if err != nil {
				return err
			}
			if values[i].shape() != want {
				return unsupported(l.position(id.Pos()), "local initializer shape mismatch")
			}
		}
	}
	for i, v := range objs {
		if values[i] != nil {
			s.values[v] = values[i]
		}
	}
	return nil
}

// assignRecord handles a whole-record copy or literal on the left of an
// assignment. Field targets (r.f = e) are deliberately refused: a record is
// modeled by its bound fields, and partial update needs a separate proof.
func (l *lowerer) assignRecord(x *ast.AssignStmt, i int, ev evaluation, s *state) (bool, error) {
	lhs := x.Lhs[i]
	if _, ok := lhs.(*ast.SelectorExpr); ok {
		return true, unsupported(l.position(lhs.Pos()), "assignment to a record field is unsupported")
	}
	id, ok := lhs.(*ast.Ident)
	if !ok {
		return false, nil
	}
	v := l.target0(id, x.Tok == token.DEFINE, *s)
	if v == nil || scalar0(v.Type(), l.intWidth) {
		return false, nil
	}
	if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
		return true, unsupported(l.position(x.TokPos), "compound assignment to a record is unsupported")
	}
	if _, isRecord := rawRecord(v.Type()); !isRecord {
		return false, nil
	}
	if x.Tok != token.DEFINE && l.records[v] != nil {
		return true, unsupported(l.position(x.Pos()), "reassignment of a record local is unsupported")
	}
	if len(x.Rhs) != len(x.Lhs) {
		return true, unsupported(l.position(x.Pos()), "tuple-producing assignment expressions are unsupported")
	}
	accepted, err := l.bindRecord(id, v, x.Rhs[i], ev, *s)
	if err != nil || !accepted {
		return true, err
	}
	return true, nil
}

func (l *lowerer) assign(x *ast.AssignStmt, s *state) error {
	if len(x.Lhs) != len(x.Rhs) {
		return unsupported(l.position(x.Pos()), "tuple-producing assignment expressions are unsupported")
	}
	var op string
	switch x.Tok {
	case token.ASSIGN, token.DEFINE:
	case token.ADD_ASSIGN:
		op = "add"
	case token.SUB_ASSIGN:
		op = "sub"
	case token.MUL_ASSIGN:
		op = "mul"
	case token.QUO_ASSIGN:
		op = "div"
	case token.REM_ASSIGN:
		op = "mod"
	default:
		return unsupported(l.position(x.TokPos), "unsupported assignment operator %s", x.Tok)
	}
	values := make([]*Expr, len(x.Rhs))
	objs := make([]types.Object, len(x.Lhs))
	ev := l.evaluation(*s)
	ev.assignmentIndex = l.mathematical
	for i := range x.Rhs {
		if sel, ok := x.Lhs[i].(*ast.SelectorExpr); ok && l.rawChecked {
			return unsupported(l.position(sel.Pos()), "assignment to a record field is unsupported")
		}
		if id, ok := x.Lhs[i].(*ast.Ident); ok && l.rawChecked {
			if v := l.target0(id, x.Tok == token.DEFINE, *s); v != nil && !scalar0(v.Type(), l.intWidth) {
				if handled, err := l.assignRecord(x, i, ev, s); handled || err != nil {
					if err == nil {
						continue
					}
					return err
				}
			}
		}
		v, err := l.target(x.Lhs[i], x.Tok == token.DEFINE, *s)
		if err != nil {
			return err
		}
		objs[i] = v
		values[i], err = l.statementValue(x.Rhs[i], s, ev, len(x.Rhs) == 1 && op == "")
		if err != nil {
			return err
		}
		want, ok := scalarWidth(v.Type(), l.intWidth)
		if !ok || values[i].shape() != want {
			return unsupported(l.position(x.Lhs[i].Pos()), "assignment shape mismatch")
		}
		if op != "" {
			a, b := s.values[v], values[i]
			loc := x.TokPos
			if ev.rawChecked {
				loc = x.Pos()
			}
			if err := ev.checkBinary(s.path, op, loc, a, b); err != nil {
				return err
			}
			values[i] = term(op, want, a, b)
			values[i].Exact = l.mathematical
		}
	}
	for i, v := range objs {
		if v != nil {
			s.values[v] = values[i]
		}
	}
	return nil
}

// scalar0 reports a scalar type without the shape.
func scalar0(t types.Type, intWidth int) bool {
	_, ok := scalarWidth(t, intWidth)
	return ok
}

// target0 is target without the diagnostic; a nil result is not an error.
func (l *lowerer) target0(e ast.Expr, define bool, s state) types.Object {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil
	}
	if define {
		if v := l.info.Defs[id]; v != nil {
			return v
		}
	}
	return l.info.Uses[id]
}
