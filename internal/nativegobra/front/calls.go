package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// callCatalog holds definitions from the exact, type-checked snapshot. A
// summary contains only parsed specifications, never the callee's body terms.
type callCatalog struct {
	fset *token.FileSet
	pkg  *types.Package
	defs map[*types.Func]*callDefinition
}

type callDefinition struct {
	fn       *ast.FuncDecl
	raw      *rawFunctionSpec
	hasLoop  bool
	loaded   bool
	requires []clause
	ensures  []clause
}

func newCallCatalog(fset *token.FileSet, pkg *types.Package) *callCatalog {
	return &callCatalog{fset: fset, pkg: pkg, defs: make(map[*types.Func]*callDefinition)}
}

func (c *callCatalog) add(info *types.Info, fn *ast.FuncDecl, raw *rawFunctionSpec) {
	if obj, ok := info.Defs[fn.Name].(*types.Func); ok {
		d := &callDefinition{fn: fn, raw: raw}
		if fn.Body != nil {
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch n.(type) {
				case *ast.ForStmt, *ast.RangeStmt:
					d.hasLoop = true
				}
				return !d.hasLoop
			})
		}
		c.defs[obj] = d
	}
}

func (c *callCatalog) clauses(d *callDefinition, params *types.Tuple) (requires, ensures []clause, err error) {
	if !d.loaded {
		d.requires, d.ensures, err = contract(c.fset, c.pkg, d.fn, params, d.raw)
		if err != nil {
			return nil, nil, err
		}
		d.loaded = true
	}
	return d.requires, d.ensures, nil
}

func (l *lowerer) statementValue(e ast.Expr, s *state, ev evaluation, allowCall bool) (*Expr, error) {
	if call, ok := ast.Unparen(e).(*ast.CallExpr); allowCall && ok && !l.info.Types[call.Fun].IsType() {
		return l.call(call, s)
	}
	if call, ok := ast.Unparen(e).(*ast.CallExpr); ok && l.rawChecked && !l.info.Types[call.Fun].IsType() {
		if _, isSel := call.Fun.(*ast.SelectorExpr); isSel {
			// Only a selector that is not a type (time.Duration(x) is a
			// qualified conversion, not a method) can be a method call.
			return l.call(call, s)
		}
	}
	return ev.expr(e, s.path)
}

// call substitutes evaluated actuals into the formal parameters, checks each
// requires on the current path, then adds the instantiated ensures to just
// that path. Every symbolic evaluation (including distinct branch paths and
// repeated calls with identical arguments) has its own result variable.
func (l *lowerer) call(call *ast.CallExpr, s *state) (*Expr, error) {
	pos := l.position(call.Pos())
	if _, isMethod := call.Fun.(*ast.SelectorExpr); isMethod && l.rawChecked {
		return l.methodCall(call, s)
	}
	fn, d, err := l.localCallTarget(call)
	if err != nil {
		return nil, err
	}
	name := fn.Name()
	if d.hasLoop || l.callerHasLoop {
		return nil, unsupported(pos, "modular calls require loop-free caller and callee")
	}
	sig := fn.Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() != 1 || len(call.Args) != sig.Params().Len() {
		return nil, unsupported(pos, "call to %s requires scalar arguments and one named scalar result", name)
	}
	result := sig.Results().At(0)
	shape, ok := scalarWidth(result.Type(), l.intWidth)
	inlinePure := d.raw != nil && d.raw.pureBoolean
	if !ok || (result.Name() == "" && !inlinePure) || result.Name() == "_" {
		return nil, unsupported(pos, "call to %s requires a named scalar result", name)
	}
	requires, ensures, err := l.calls.clauses(d, sig.Params())
	if err != nil {
		return nil, err
	}
	if len(ensures) == 0 && !inlinePure {
		return nil, unsupported(pos, "call to %s requires a checked postcondition", name)
	}
	values, err := l.captureScalarActuals(call, s, sig.Params(), name)
	if err != nil {
		return nil, err
	}
	l.dependencies[fn.Name()] = true
	if err := l.applyCallClauses(s, name, pos, values, requires, true); err != nil {
		return nil, err
	}
	if inlinePure {
		l.function.HasInlinePureCalls = true
		// Only the validated total source expression is used here. No
		// ensures or otherwise unproved summary becomes a caller premise.
		ret := d.fn.Body.List[0].(*ast.ReturnStmt)
		body := evaluation{intWidth: l.intWidth, info: l.info, values: values, position: l.position, record: l.goal}
		return body.expr(ret.Results[0], s.path)
	}
	out := term("var", shape)
	// This prefix cannot appear in a Go identifier and is distinct from user
	// inputs. It also keeps abstract model entries stable across solver runs.
	out.Name = fmt.Sprintf("$call%d:%s", len(l.function.CallResults)+1, fn.Name())
	l.function.CallResults = append(l.function.CallResults, out)
	values[result] = out
	if err := l.applyCallClauses(s, name, pos, values, ensures, false); err != nil {
		return nil, err
	}
	return out, nil
}

func (l *lowerer) localCallTarget(call *ast.CallExpr) (*types.Func, *callDefinition, error) {
	pos := l.position(call.Pos())
	id, direct := call.Fun.(*ast.Ident)
	if !direct {
		return nil, nil, unsupported(pos, "ordinary calls must be direct calls to local scalar functions")
	}
	fn, _ := l.info.Uses[id].(*types.Func)
	d := l.calls.defs[fn]
	if d == nil || fn.Pkg() != l.calls.pkg || d.fn.Recv != nil || d.fn.Type.TypeParams != nil || d.fn.Body == nil || call.Ellipsis.IsValid() {
		return nil, nil, unsupported(pos, "call to %s requires an ordinary local scalar definition", id.Name)
	}
	return fn, d, nil
}

func (l *lowerer) captureScalarActuals(call *ast.CallExpr, s *state, params *types.Tuple, callee string) (map[types.Object]*Expr, error) {
	ev := l.evaluation(*s)
	values := make(map[types.Object]*Expr, len(call.Args)+1)
	for i, arg := range call.Args {
		value, err := ev.expr(arg, s.path)
		if err != nil {
			return nil, err
		}
		param := params.At(i)
		want, ok := scalarWidth(param.Type(), l.intWidth)
		if !ok || value.shape() != want || param.Name() == "" || param.Name() == "_" {
			return nil, unsupported(l.position(arg.Pos()), "call to %s requires named scalar parameters with matching argument shapes", callee)
		}
		values[param] = value
	}
	return values, nil
}

func (l *lowerer) applyCallClauses(s *state, callee string, pos token.Position, values map[types.Object]*Expr, clauses []clause, requires bool) error {
	for _, c := range clauses {
		// Evaluate mathematical clauses without adding obligation-only finite
		// arithmetic checks for a nondeterministically chosen result. Dynamic
		// narrowing conversions are unsupported here; exact terms require the
		// exact backend before this relation can be used as a premise.
		ev := evaluation{intWidth: l.intWidth, rawChecked: l.rawChecked, info: c.info, values: values, logical: true, position: func(token.Pos) token.Position { return c.pos }}
		cond, err := ev.expr(c.expr, s.path)
		if err != nil {
			return err
		}
		l.function.ExactCallContracts = l.function.ExactCallContracts || HasExactTerms([]*Expr{cond})
		if requires {
			if err := l.goal(s.path, Goal{Condition: cond, Position: pos, Reason: "callee precondition: " + callee, Callee: callee}); err != nil {
				return err
			}
		}
		s.path = and(s.path, cond)
	}
	return nil
}

// validateCallDAG runs on all lowered definitions, including syntactically
// present calls on unreachable branches. It never permits recursive summaries.
func (p *Program) validateCallDAG() error {
	byName := make(map[string]Function, len(p.Functions))
	for _, fn := range p.Functions {
		byName[fn.Name] = fn
	}
	active, done := make(map[string]bool), make(map[string]bool)
	var visit func(Function) error
	visit = func(fn Function) error {
		if done[fn.Name] {
			return nil
		}
		active[fn.Name] = true
		for _, name := range fn.Dependencies {
			dep, ok := byName[name]
			if !ok {
				return unsupported(fn.Position, "missing local definition %s", name)
			}
			if active[name] {
				return unsupported(fn.Position, "recursive scalar call dependency %s -> %s", fn.Name, name)
			}
			if err := visit(dep); err != nil {
				return err
			}
		}
		delete(active, fn.Name)
		done[fn.Name] = true
		return nil
	}
	for _, fn := range p.Functions {
		if err := visit(fn); err != nil {
			return err
		}
	}
	return nil
}

// method resolves x.m(...) to a method declared in this snapshot on a bound
// record value x. Nothing else is a method call here.
func (l *lowerer) method(sel *ast.SelectorExpr) *types.Func {
	switch ast.Unparen(sel.X).(type) {
	case *ast.Ident, *ast.CompositeLit:
	default:
		return nil
	}
	fn, _ := l.info.Uses[sel.Sel].(*types.Func)
	if fn == nil || fn.Pkg() != l.calls.pkg || fn.Type().(*types.Signature).Recv() == nil {
		return nil
	}
	return fn
}

// methodCall inlines the checked source of a single-return method whose
// receiver fields and parameters are bound to the call's actuals. No summary
// is trusted: each overflow obligation is recorded at the method's own source
// position, exactly where the pinned reference reports it. The callee's own
// proof stays separately checked as a function of fresh inputs.
func (l *lowerer) methodCall(call *ast.CallExpr, s *state) (*Expr, error) {
	pos := l.position(call.Pos())
	sel, _ := call.Fun.(*ast.SelectorExpr)
	fn := l.method(sel)
	if fn == nil || l.calls.defs[fn] == nil {
		return nil, unsupported(pos, "method call requires a declared method on a bound record value")
	}
	if l.inlineActive[fn] || len(l.inlineActive) >= 16 {
		return nil, unsupported(pos, "recursive or deeply nested record method inlining")
	}
	if l.inlineActive == nil {
		l.inlineActive = make(map[*types.Func]bool)
	}
	l.inlineActive[fn] = true
	defer delete(l.inlineActive, fn)

	d := l.calls.defs[fn]
	if d.hasLoop || l.callerHasLoop {
		return nil, unsupported(pos, "modular calls require loop-free caller and callee")
	}
	sig := fn.Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() != 1 || len(call.Args) != sig.Params().Len() || call.Ellipsis.IsValid() {
		return nil, unsupported(pos, "method call requires scalar arguments and one result")
	}
	if d.raw == nil || d.fn.Body == nil || len(d.raw.clauses) != 0 || len(d.fn.Body.List) != 1 {
		return nil, unsupported(pos, "method inlining requires a contract-free single-return method body")
	}
	ret, ok := d.fn.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return nil, unsupported(pos, "method inlining requires a single return expression")
	}
	result := sig.Results().At(0)
	shape, ok := scalarWidth(result.Type(), l.intWidth)
	if !ok || result.Name() == "_" {
		return nil, unsupported(pos, "method call requires one scalar result")
	}
	recv := sig.Recv()
	if recv == nil || recv.Name() == "" {
		return nil, unsupported(pos, "method call requires a named value receiver")
	}
	ev := l.evaluation(*s)
	var src map[types.Object]*Expr
	switch recvExpr := ast.Unparen(sel.X).(type) {
	case *ast.Ident:
		bound, ok := l.records[l.info.Uses[recvExpr]]
		if !ok || bound == nil {
			return nil, unsupported(pos, "method call receiver is not a bound record value")
		}
		src = bound
	case *ast.CompositeLit:
		// A literal receiver: every field is the checked source term of
		// its element expression, evaluated before the method body.
		if _, isNamed := l.info.TypeOf(recvExpr).(*types.Named); !isNamed {
			return nil, unsupported(pos, "method call receiver literal must be a declared record")
		}
		declared, actuals, err := ev.recordCallArgument(recvExpr, structOf(l.info.TypeOf(recvExpr)))
		if err != nil {
			return nil, err
		}
		src = make(map[types.Object]*Expr, len(declared))
		for k, f := range declared {
			src[f] = actuals[k]
		}
	default:
		return nil, unsupported(pos, "method call receiver must be a named record value or a record literal")
	}
	fields, ok := rawRecordFields(structOf(recv.Type()), l.intWidth)
	if !ok {
		return nil, unsupported(pos, "method receiver type is not a supported record")
	}
	if l.records == nil {
		l.records = make(map[types.Object]map[types.Object]*Expr)
	}
	// Bind the callee's receiver object to the caller's actual field terms
	// in this lowerer, so x.f inside the inlined body reads the actual.
	callee := make(map[types.Object]*Expr, len(fields))
	for _, f := range fields {
		v := src[f]
		if v == nil {
			return nil, unsupported(pos, "method call receiver field %q is not bound", f.Name())
		}
		callee[f] = v
	}
	// The callee's receiver object is bound only for the duration of this
	// inlining: the same object may already be bound by this lowerer (when
	// lowering the method itself, or an earlier call with other actuals).
	savedRecv, hadRecv := l.records[recv]
	l.records[recv] = callee
	defer func() {
		if hadRecv {
			l.records[recv] = savedRecv
		} else {
			delete(l.records, recv)
		}
	}()
	values := make(map[types.Object]*Expr, len(fields)+len(call.Args))
	for _, f := range fields {
		values[f] = callee[f]
	}
	for i, arg := range call.Args {
		param := sig.Params().At(i)
		if st, isRecord := rawRecord(param.Type()); isRecord {
			// A record argument binds the callee's record parameter to the
			// actual's field terms, in place, for the inlined body.
			lit, ok := ast.Unparen(arg).(*ast.CompositeLit)
			if !ok || param.Name() == "" || param.Name() == "_" {
				return nil, unsupported(l.position(arg.Pos()), "record argument requires a record literal")
			}
			declared, actuals, err := ev.recordCallArgument(lit, st)
			if err != nil {
				return nil, err
			}
			if l.records == nil {
				l.records = make(map[types.Object]map[types.Object]*Expr)
			}
			bound := make(map[types.Object]*Expr, len(declared))
			for k, f := range declared {
				bound[f] = actuals[k]
			}
			// Restore the caller's own binding of this record parameter
			// after the inlined body has been lowered.
			saved, had := l.records[param]
			l.records[param] = bound
			defer func() {
				if had {
					l.records[param] = saved
				} else {
					delete(l.records, param)
				}
			}()
			for k, f := range declared {
				values[f] = actuals[k]
			}
			continue
		}
		v, err := ev.expr(arg, s.path)
		if err != nil {
			return nil, err
		}
		want, ok := scalarWidth(param.Type(), l.intWidth)
		if !ok || v.shape() != want || param.Name() == "" || param.Name() == "_" {
			return nil, unsupported(l.position(arg.Pos()), "method call requires named scalar parameters with matching argument shapes")
		}
		values[param] = v
	}
	l.dependencies[l.methodName(fn)] = true
	l.function.HasInlinePureCalls = true
	l.function.HasInlinedMethods = true
	name := l.methodName(fn)
	record := func(path *Expr, g Goal) error {
		g.InlinedCallee = name
		return l.goal(path, g)
	}
	body := evaluation{intWidth: l.intWidth, info: l.info, values: values, rawChecked: l.rawChecked, records: l.records, path: s.path, position: l.position, record: record,
		methodCall: func(call *ast.CallExpr, path *Expr) (*Expr, error) {
			return l.methodCall(call, &state{path: path, values: values})
		}}
	out, err := body.expr(ret.Results[0], s.path)
	if err != nil {
		return nil, err
	}
	if out.shape() != shape {
		return nil, unsupported(pos, "method result shape mismatch")
	}
	return out, nil
}

// methodName is the qualified dependency name of a method.
func (l *lowerer) methodName(fn *types.Func) string {
	sig := fn.Type().(*types.Signature)
	if r := sig.Recv(); r != nil {
		if n, ok := r.Type().(*types.Named); ok {
			return n.Obj().Name() + "." + fn.Name()
		}
	}
	return fn.Name()
}
