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
	return ev.expr(e, s.path)
}

// call substitutes evaluated actuals into the formal parameters, checks each
// requires on the current path, then adds the instantiated ensures to just
// that path. Every symbolic evaluation (including distinct branch paths and
// repeated calls with identical arguments) has its own result variable.
func (l *lowerer) call(call *ast.CallExpr, s *state) (*Expr, error) {
	pos := l.position(call.Pos())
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
