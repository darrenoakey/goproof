package front

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Captures reference immutable terms and the resolved declaration. They do
// not retain an AST argument to re-evaluate after locals or results change.
type deferredCall struct {
	callee   string
	position token.Position
	actuals  map[types.Object]*Expr
	requires []clause
}

const maxDefers = 64

func (l *lowerer) registerDefer(stmt *ast.DeferStmt, s *state) error {
	p := l.position(stmt.Defer)
	if l.rawDeferLines != nil {
		// The pinned raw Gobra encoder orders by source line only. A
		// same-line tie is outside the claimed reference semantics.
		if old, ok := l.rawDeferLines[p.Line]; ok && old != stmt.Defer {
			return unsupported(p, "raw defer registrations must use distinct source lines")
		}
		l.rawDeferLines[p.Line] = stmt.Defer
	}
	if l.callerHasLoop || len(s.deferred) >= maxDefers {
		return unsupported(p, "defer requires a loop-free body and at most %d registrations per path", maxDefers)
	}
	fn, d, err := l.localCallTarget(stmt.Call)
	if err != nil {
		return err
	}
	if d.hasLoop || (d.raw != nil && d.raw.pure) {
		return unsupported(p, "defer requires an ordinary loop-free scalar callee, not a raw pure expression")
	}
	sig := fn.Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() != 0 || sig.Params().Len() != len(stmt.Call.Args) {
		return unsupported(p, "defer currently requires a local void function with scalar parameters")
	}
	for i := 0; i < sig.Params().Len(); i++ {
		if _, ok := scalarWidth(sig.Params().At(i).Type(), l.intWidth); !ok {
			return unsupported(p, "defer of heap, reference or aggregate arguments is unsupported")
		}
	}
	requires, _, err := l.calls.clauses(d, sig.Params())
	if err != nil {
		return err
	}
	actuals, err := l.captureScalarActuals(stmt.Call, s, sig.Params(), fn.Name())
	if err != nil {
		return err
	}
	l.dependencies[fn.Name()] = true
	l.function.HasDeferredCalls = true
	// Branches may share the predecessor's slice. Force a new backing store
	// on append so sibling registrations cannot overwrite one another.
	s.deferred = append(s.deferred[:len(s.deferred):len(s.deferred)], deferredCall{
		callee: fn.Name(), position: p, actuals: actuals, requires: requires,
	})
	return nil
}

// Execute at normal exit, after return expressions are evaluated and before
// postconditions. A verified scalar-only callee has no caller-visible stores;
// its preconditions are obligations, and no deferred contract is trusted.
func (l *lowerer) runDeferred(s *state) error {
	for i := len(s.deferred) - 1; i >= 0; i-- {
		call := s.deferred[i]
		if err := l.applyCallClauses(s, call.callee, call.position, call.actuals, call.requires, true); err != nil {
			return err
		}
	}
	return nil
}
