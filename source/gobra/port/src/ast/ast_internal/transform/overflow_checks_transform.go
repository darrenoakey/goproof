// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/transform/OverflowChecksTransform.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Source-only status and known parity limits:
//   - Expr.getSubExpressions and the downstream filter/map/foldRight use
//     retained typed source Set factories and structural key laws. Unknown
//     native structural domains remain explicit technical refusals.
//   - Assignee.op is mapped through in.AssigneeOp; the returned Expr's type/info are accessed via
//     the Go interface methods.
//   - reporting.ParserInternal / *reporting.ParserSingle.CreateAnnotatedInfo / OverflowCheckAnnotation
//     are present in port/src/reporting.
package transform

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/reporting"
	util "gobra-direct/util"
)

// overflowChecksTransform mirrors `object OverflowChecksTransform extends InternalTransform`.
type overflowChecksTransform struct{}

// OverflowChecksTransform adds overflow checks to programs written in Gobra's internal language.
var OverflowChecksTransform InternalTransform = overflowChecksTransform{}

// Name returns "add_integer_overflow_checks".
func (overflowChecksTransform) Name() string { return "add_integer_overflow_checks" }

// Transform applies the overflow check transformation to every member.
func (overflowChecksTransform) Transform(p *in.Program) *in.Program {
	return TransformMembers(overflowMemberTrans)(p)
}

// overflowMemberTrans adds overflow checks to functions, methods and pure functions/methods.
// Predicates, assertions and other non-executable code are not checked.
func overflowMemberTrans(member in.Member) in.Member {
	switch m := member.(type) {
	// adds overflow checks per statement and assumes bounds of arguments at the start of the body
	case *in.Function:
		return in.NewFunction(m.Name, m.Args, m.Results, m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations, mapMethodBody(m.Body), m.Info)

	// same as functions
	case *in.Method:
		return in.NewMethod(m.Receiver, m.Name, m.Args, m.Results, m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations, mapMethodBody(m.Body), m.Info)

	// adds a post-condition checking that the body expression is within bounds
	case *in.PureFunction:
		if !m.Body.Defined {
			return m
		}
		newPost := append(append([]in.Assertion{}, m.Posts...), getPureBlockPosts(m.Body.Value, m.Results)...)
		return in.NewPureFunction(m.Name, m.Args, m.Results, m.Pres, newPost, m.TerminationMeasures, m.BackendAnnotations, m.Body, m.IsOpaque, m.Info)

	// same as pure functions
	case *in.PureMethod:
		if !m.Body.Defined {
			return m
		}
		newPost := append(append([]in.Assertion{}, m.Posts...), getPureBlockPosts(m.Body.Value, m.Results)...)
		return in.NewPureMethod(m.Receiver, m.Name, m.Args, m.Results, m.Pres, newPost, m.TerminationMeasures, m.BackendAnnotations, m.Body, m.IsOpaque, m.Info)
	}
	return member
}

// mapMethodBody applies computeNewBody to an optional body; a nil body stays nil (Scala `body map`).
func mapMethodBody(body *in.MethodBody) *in.MethodBody {
	if body == nil {
		return nil
	}
	return computeNewBody(body)
}

// computeNewBody adds overflow checks to the body of a method.
func computeNewBody(body *in.MethodBody) *in.MethodBody {
	stmts := make([]in.Stmt, len(body.Seqn.Stmts))
	for i, s := range body.Seqn.Stmts {
		stmts[i] = stmtTransform(s)
	}
	seqn := in.NewMethodBodySeqn(stmts, body.Seqn.Info)
	post := make([]in.Stmt, len(body.Postprocessing))
	for i, s := range body.Postprocessing {
		post[i] = stmtTransform(s)
	}
	return in.NewMethodBody(body.Decls, seqn, post, body.Info)
}

// getPureBlockPosts computes the post-conditions for pure functions and methods checking that the
// expression result is within the bounds of its type.
func getPureBlockPosts(body in.Expr, results []*in.ParameterOut) []in.Assertion {
	// relies on the current assumption that pure functions and methods must have exactly one result argument
	if len(results) != 1 {
		util.Violation("Pure functions and methods must have exactly one result argument")
	}
	return []in.Assertion{assertionExprInBounds(body, results[0].Typ, createAnnotatedInfo(body.GetInfo()))}
}

// stmtTransform adds overflow checks to a statement.
func stmtTransform(stmt in.Stmt) in.Stmt {
	switch s := stmt.(type) {
	case *in.Block:
		return in.NewBlock(s.Decls, mapStmts(s.Stmts), s.Info)

	case *in.Seqn:
		return in.NewSeqn(mapStmts(s.Stmts), s.Info)

	case *in.If:
		condInfo := createAnnotatedInfo(s.Cond.GetInfo())
		assertCond := in.NewAssert(assertionExprInBounds(s.Cond, s.Cond.GetTyp(), condInfo), condInfo)
		ifStmt := in.NewIf(s.Cond, stmtTransform(s.Thn), stmtTransform(s.Els), s.Info)
		return in.NewSeqn([]in.Stmt{assertCond, ifStmt}, s.Info)

	case *in.While:
		condInfo := createAnnotatedInfo(s.Cond.GetInfo())
		assertCond := in.NewAssert(assertionExprInBounds(s.Cond, s.Cond.GetTyp(), condInfo), condInfo)
		// the loop guard is checked once, before the loop (Scala hoists the check out of the While)
		whileStmt := in.NewWhile(s.Cond, s.Invs, s.TerminationMeasure, stmtTransform(s.Body), s.Info)
		return in.NewSeqn([]in.Stmt{assertCond, whileStmt}, s.Info)

	case *in.SingleAss:
		info := createAnnotatedInfo(s.Right.GetInfo())
		assertBounds := in.NewAssert(assertionExprInBounds(s.Right, assigneeOp(s.Left).GetTyp(), info), info)
		return in.NewSeqn([]in.Stmt{assertBounds, s}, assigneeOp(s.Left).GetInfo())

	case *in.FunctionCall:
		return in.NewSeqn(append(genOverflowChecksExprs(s.Args), s), s.Info)

	case *in.MethodCall:
		return in.NewSeqn(append(genOverflowChecksExprs(append([]in.Expr{s.Recv}, s.Args...)), s), s.Info)

	case *in.New:
		return in.NewSeqn(append(genOverflowChecksExprs([]in.Expr{s.Expr}), s), s.Info)

	case *in.GoFunctionCall:
		return in.NewSeqn(append(genOverflowChecksExprs(s.Args), s), s.Info)

	case *in.GoMethodCall:
		return in.NewSeqn(append(genOverflowChecksExprs(append([]in.Expr{s.Recv}, s.Args...)), s), s.Info)

	case *in.Defer:
		switch d := s.Stmt.(type) {
		case *in.FunctionCall:
			return in.NewSeqn(append(genOverflowChecksExprs(d.Args), s), s.Info)
		case *in.MethodCall:
			return in.NewSeqn(append(genOverflowChecksExprs(append([]in.Expr{d.Recv}, d.Args...)), s), s.Info)
		case *in.Fold, *in.Unfold, *in.PredExprFold, *in.PredExprUnfold:
			return s
		}
		util.Violation("Unexpected case reached.")

	case *in.Send:
		return in.NewSeqn(append(genOverflowChecksExprs([]in.Expr{s.Expr}), s), s.Info)

	case *in.MakeSlice:
		args := []in.Expr{s.LenArg}
		if s.CapArg.Defined {
			args = append(args, s.CapArg.Value)
		}
		return in.NewSeqn(append(genOverflowChecksExprs(args), s), s.Info)

	case *in.MakeChannel:
		return in.NewSeqn(append(genOverflowChecksExprs(optionalExprs(s.BufferSizeArg)), s), s.Info)

	case *in.MakeMap:
		return in.NewSeqn(append(genOverflowChecksExprs(optionalExprs(s.InitialSpaceArg)), s), s.Info)

	case *in.SafeMapLookup:
		return in.NewSeqn(append(genOverflowChecksExprs([]in.Expr{s.MapLookup.Base, s.MapLookup.Index}), s), s.Info)

	case *in.Critical:
		return in.NewCritical(s.Inv, s.InvIsInv, s.OpenInvs, stmtTransform(s.Body), s.Info)

	// explicitly matches remaining statements to detect non-exhaustive pattern matching if a new statement is added
	case *in.Inhale, *in.Exhale, *in.Assert, *in.Refute, *in.Assume, *in.AssignSuchThat,
		*in.Return, *in.Fold, *in.Unfold, *in.PredExprFold, *in.PredExprUnfold, *in.Outline,
		*in.SafeTypeAssertion, *in.SafeReceive, *in.Label, *in.Initialization, *in.PatternMatchStmt:
		return s
	}
	util.Violation("Unexpected case reached.")
	return nil
}

// mapStmts applies stmtTransform to each statement.
func mapStmts(stmts []in.Stmt) []in.Stmt {
	out := make([]in.Stmt, len(stmts))
	for i, s := range stmts {
		out[i] = stmtTransform(s)
	}
	return out
}

// optionalExprs returns the defined value of an optional expression as a slice.
func optionalExprs(opt in.ExprOpt) []in.Expr {
	if opt.Defined {
		return []in.Expr{opt.Value}
	}
	return nil
}

// genOverflowChecksExprs generates one overflow-check assertion per expression.
func genOverflowChecksExprs(exprs []in.Expr) []in.Stmt {
	out := make([]in.Stmt, 0, len(exprs))
	for _, e := range exprs {
		info := createAnnotatedInfo(e.GetInfo())
		out = append(out, in.NewAssert(assertionExprInBounds(e, e.GetTyp(), info), info))
	}
	return out
}

// exprWithType retains the fresh source Tuple2 allocation for each map callback.
type exprWithType struct {
	e in.Expr
	t in.Type
}

var overflowExprWithTypeOps = func() *scalachamp.Ops[*exprWithType] {
	ops, known := scalachamp.NewOps(
		func(p *exprWithType) (uint32, bool) {
			if p == nil { return 0, false }
			e, ok := in.ScopedCGExprHash(p.e); if !ok { return 0, false }
			t, ok := in.ScopedSourceInternalTypeHash(p.t); if !ok { return 0, false }
			return util.ScalaCaseClassValueHash("Tuple2", e, t)
		},
		func(p, q *exprWithType) (bool, bool) {
			if p == nil || q == nil { return false, false }
			if p == q { return true, true }
			same, ok := in.ScopedCGExprEqual(p.e, q.e)
			if !ok || !same { return same, ok }
			return in.ScopedSourceInternalTypeEqual(p.t, q.t)
		},
		func(p, q *exprWithType) (bool, bool) {
			if p == nil || q == nil { return false, false }
			return p == q, true
		},
	)
	if !known { panic("source overflow Tuple2 key domain unavailable") }
	return ops
}()

// assertionExprInBounds checks if expr and its subexpressions are within bounds given by their type.
func assertionExprInBounds(expr in.Expr, typ in.Type, info reporting.ParserInfo) in.Assertion {
	trueLit := in.NewBoolLit(true, info)

	// genAssertionExpr encodes the bounds of a bounded integer type; other types are unconstrained.
	genAssertionExpr := func(e in.Expr, t in.Type) in.Expr {
		it, ok := t.(*in.IntT)
		if !ok {
			return trueLit
		}
		bk, ok := it.Kind.(util.BoundedIntegerKind)
		if !ok {
			return trueLit
		}
		return in.NewAnd(
			in.NewAtMostCmp(in.NewIntLit(bk.Lower(), util.UnboundedInteger, util.Decimal, info), e, info),
			in.NewAtMostCmp(e, in.NewIntLit(bk.Upper(), util.UnboundedInteger, util.Decimal, info), info),
			info,
		)
	}

	// Exact source filter phase precedes every Tuple2 map callback.
	sub, known := in.ScopedSourceSubExpressions(expr)
	if !known { panic("source overflow subexpression Set unavailable") }
	intSub, known := sub.Filter(func(e in.Expr) (bool, bool) {
		_, yes := e.GetTyp().(*in.IntT)
		return yes, true
	}, false)
	if !known { panic("source overflow integer filter unavailable") }

	// StrictOptimizedIterableOps.map: iterator.next, evaluate callback,
	// addOne to the original iterableFactory builder. The equal-root branch
	// retains expr itself (not the structurally equal Set representative)
	// and does not evaluate the representative's typ again.
	ints, known := scalachamp.NewBuilder(overflowExprWithTypeOps, intSub.Factory())
	if !known || !intSub.Each(func(e in.Expr) bool {
		same, ok := in.ScopedCGExprEqual(e, expr)
		if !ok { return false }
		if same { return ints.Add(&exprWithType{expr, typ}) }
		return ints.Add(&exprWithType{e, e.GetTyp()})
	}) { panic("source overflow expression/type Set unavailable") }
	intSubExprsWithType := ints.Result()

	valuesWithinBounds, known := intSubExprsWithType.Filter(func(p *exprWithType) (bool, bool) {
		switch p.e.(type) {
		case in.Var, *in.FieldRef, *in.IndexedExp, *in.Deref:
			return true, true
		default:
			return false, true
		}
	}, false)
	if !known { panic("source overflow values filter unavailable") }

	// Source map constructs ALL assertion expressions, including deduplication
	// (the unbounded case returns the same trueLit), before foldRight starts.
	// IterableOnceOps.foldRight reverses the actual resulting Set iterator.
	computeAssertions := func(ps scalachamp.Set[*exprWithType]) in.Expr {
		b, ok := scalachamp.NewBuilder(in.ScopedSourceExprSetOps(), ps.Factory())
		if !ok || !ps.Each(func(p *exprWithType) bool {
			return b.Add(genAssertionExpr(p.e, p.t))
		}) { panic("source overflow assertion Set unavailable") }
		values, ok := b.Result().Elements()
		if !ok { panic("source overflow assertion iterator unavailable") }
		var acc in.Expr = trueLit
		for i := len(values) - 1; i >= 0; i-- {
			acc = in.NewAnd(values[i], acc, info)
		}
		return acc
	}

	// assumptions for the values that are considered within bounds
	assumptions := computeAssertions(valuesWithinBounds)
	// assertions that need to be verified assuming the expressions in `assumptions`
	obligations := in.NewExprAssertion(computeAssertions(intSubExprsWithType), info)
	return in.NewImplication(assumptions, obligations, info)
}

// assigneeOp returns the location that an assignee writes to (Scala `l.op`).
func assigneeOp(l in.Assignee) in.Expr {
	return in.AssigneeOp(l)
}

// createAnnotatedInfo annotates parser info with the overflow check annotation.
func createAnnotatedInfo(info reporting.ParserInfo) reporting.ParserInfo {
	switch i := info.(type) {
	case *reporting.ParserSingle:
		return i.CreateAnnotatedInfo(&reporting.OverflowCheckAnnotation{})
	}
	if info == reporting.ParserInternal {
		return info
	}
	util.Violation("info is expected to be a Single")
	return nil
}
