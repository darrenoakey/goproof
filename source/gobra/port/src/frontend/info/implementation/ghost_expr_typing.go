// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/GhostExprTyping.scala.
//
// Placement: Scala `trait GhostExprTyping extends BaseTyping { this: TypeInfoImpl => }` is a mixin on
// TypeInfoImpl, so it is translated as methods on *TypeInfoImpl in package implementation (same placement
// as the other ghost files; integration owner ruling, board 110455).
//
// Provisional bindings (hub members not yet Go methods on *TypeInfoImpl): isExpr/isExprOut, isType,
// exprType, typ, typeSymbType, typOfExprOrType, exprOrType, miscType, underlyingType, assignableTo errors,
// comparableTypes/ghostComparableTypes/mergeableTypes/allMergeableTypes errors, typeMerge, typeMergeAll,
// assignableToSpec (see ghost_misc_typing.go), label, tryEnclosingOutline, tryEnclosingFunctionOrMethod,
// isEnclosingMayInit, isEnclosingPureMember, isEnclosingGhost, isInterfaceType, entity, resolve, tree
// accessors, allChildren, config flags (requireTriggers, hyperMode, enableExperimentalHyperFeatures,
// typeBounds), isEffectfulConversion, asExpr, and the attr-cached isPureExprAttr / isWeaklyPureExprAttr.
//
// Translation notes (behaviour preserved):
//   - Scala `error(n, msg, cond)` is sourcebase.ErrorMessage; `error(n, msg)` is unconditional.
//   - Scala `violation(msg)` is util.Violation, which panics.
//   - The Scala `@unused` helpers validTriggerPattern, validTrigger and combineTriggerResults are dead code
//     (validTriggers is disabled upstream); they are kept as in the source.
//   - Scala pattern matching on sealed family members is Go type switches.
package implementation

import (
	"fmt"
	"math/big"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	"gobra-direct/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// wellDefGhostExpr returns the well-definedness messages of a ghost expression.
// Scala: private[typing] def wellDefGhostExpr(expr: PGhostExpression): Messages.
func (t *TypeInfoImpl) wellDefGhostExpr(expr ast.PGhostExpression) []sourcebase.Message {
	switch n := expr.(type) {
	case *ast.POld:
		return append(t.isExprOut(n.Operand), t.isPureExpr(n.Operand)...)

	case *ast.PLabeledOld:
		out := append(t.isExprOut(n.Operand), t.isPureExpr(n.Operand)...)
		switch t.Label().Apply(n.Label).(type) {
		case *st.Label, *st.WandLhsLabel:
			return out
		default:
			return append(out, sourcebase.ErrorMessage(n.Label, fmt.Sprintf("%v is not a label in scope", n.Label), true)...)
		}

	case *ast.PBefore:
		out := append(t.isExprOut(n), t.isPureExpr(n)...)
		_, inOutline := t.TryEnclosingOutline().Apply(n)()
		return append(out, sourcebase.ErrorMessage(n, "before expressions can only be used inside outline statements.", !inOutline)...)

	case *ast.PConditional:
		mayInit := t.IsEnclosingMayInit(n)
		var out []sourcebase.Message
		// check whether all operands are actually expressions indeed
		out = append(out, t.isExprOut(n.Cond)...)
		out = append(out, t.isExprOut(n.Thn)...)
		out = append(out, t.isExprOut(n.Els)...)
		// check that `cond` is of type bool
		out = append(out, t.AssignableTo().Errors(assignTriple{t.exprType(n.Cond), st.BooleanT, mayInit}, expr)...)
		// check that `thn` and `els` have a common type
		out = append(out, t.MergeableTypes().Errors(typePair{t.exprType(n.Thn), t.exprType(n.Els)}, expr)...)
		// check that all subexpressions are pure.
		out = append(out, t.isPureExpr(n.Cond)...)
		out = append(out, t.isWeaklyPureExpr(n.Thn)...)
		return append(out, t.isWeaklyPureExpr(n.Els)...)

	case *ast.PForall:
		// check whether all triggers are valid and consistent; the Scala validTriggers is disabled upstream
		out := t.validTriggers(n.Vars, n.Triggers)
		out = append(out, t.assignableToSpec(n.Body)...)
		// check that the user provided triggers when running with --requireTriggers
		requireTriggers := configFlag(t.config.RequireTriggers())
		out = append(out, sourcebase.ErrorMessage(n, "found a quantifier without triggers.", requireTriggers && n.Triggers.Len() == 0)...)
		return append(out, t.relationalQuantifierMessages(n.Body)...)

	case *ast.PExists:
		mayInit := t.IsEnclosingMayInit(n)
		out := t.validTriggers(n.Vars, n.Triggers)
		out = append(out, t.assignableToSpec(n.Body)...)
		out = append(out, t.AssignableTo().Errors(assignTriple{t.exprType(n.Body), st.BooleanT, mayInit}, expr)...)
		requireTriggers := configFlag(t.config.RequireTriggers())
		out = append(out, sourcebase.ErrorMessage(n, "found a quantifier without triggers.", requireTriggers && n.Triggers.Len() == 0)...)
		return append(out, t.relationalQuantifierMessages(n.Body)...)

	case *ast.PImplication:
		mayInit := t.IsEnclosingMayInit(n)
		out := append(t.isExprOut(n.Left), t.isExprOut(n.Right)...)
		// check whether the left operand is a Boolean expression
		out = append(out, t.AssignableTo().Errors(assignTriple{t.exprType(n.Left), st.BooleanT, mayInit}, expr)...)
		// check whether the right operand is either Boolean or an assertion
		return append(out, t.assignableToSpec(n.Right)...)

	case *ast.PMagicWand:
		out := append(t.isExprOut(n.Left), t.isExprOut(n.Right)...)
		// check whether the left operand is a Boolean or an assertion
		out = append(out, t.assignableToSpec(n.Left)...)
		// check whether the right operand is either Boolean or an assertion
		return append(out, t.assignableToSpec(n.Right)...)

	case *ast.PClosureImplements:
		return append(t.isPureExpr(n.Closure), t.wellDefIfClosureMatchesSpec(n.Closure, n.Spec)...)

	case *ast.PLet:
		out := append(t.isExprOut(n.Op), t.isWeaklyPureExpr(n.Op)...)
		for _, b := range n.Ass.Right.Values() {
			out = append(out, t.isPureExpr(b)...)
		}
		return append(out, t.supportedLetAssignment(n.Ass)...)

	case *ast.PAccess:
		mayInit := t.IsEnclosingMayInit(n)
		permWellDef := sourcebase.ErrorMessage(n.Perm,
			fmt.Sprintf("expected perm or integer division expression, but got %v", n.Perm),
			!t.AssignableTo().Apply(assignTriple{t.exprType(n.Perm), st.PermissionT, mayInit}))
		isPredicate := false
		if r, ok := t.Resolve(n.Exp); ok {
			switch r.(type) {
			case *ap.PredicateCall, *ap.PredExprInstance:
				isPredicate = true
			}
		}
		expWellDef := sourcebase.NoMessages()
		if !isPredicate {
			argT := t.exprType(n.Exp)
			// Not all pointer types are supported currently. Later, we can just check isPointerType.
			supported := false
			if single, ok := t.single(t.UnderlyingType().Apply(argT)); ok {
				switch single.(type) {
				case st.PointerT, *st.SliceT, *st.MapT:
					supported = true
				default:
					supported = single == st.NilType
				}
			}
			if !supported {
				expWellDef = sourcebase.ErrorMessage(n, fmt.Sprintf("expected expression with pointer or predicate type, but got %v", argT), true)
			}
		}
		out := append(permWellDef, expWellDef...)
		return append(out, t.noExplicitPermAmountInPureMember(n, n.Perm)...)

	case *ast.PPredicateAccess:
		isPredicate := false
		if r, ok := t.Resolve(n.Pred); ok {
			switch r.(type) {
			case *ap.PredicateCall, *ap.PredExprInstance:
				isPredicate = true
			}
		}
		predWellDef := sourcebase.NoMessages()
		if !isPredicate {
			predWellDef = sourcebase.ErrorMessage(n, fmt.Sprintf("expected reference, dereference, field selection, or predicate expression instance, but got %v", n.Pred), true)
		}
		out := append(predWellDef, sourcebase.ErrorMessage(n, "Cannot reveal a predicate access.", n.Pred.Reveal)...)
		return append(out, t.noExplicitPermAmountInPureMember(n, n.Perm)...)

	case *ast.PTypeOf:
		isExp := t.isExprOut(n.Exp)
		if len(isExp) == 0 {
			typ := t.UnderlyingType().Apply(t.exprType(n.Exp))
			_, isItf := typ.(*st.InterfaceT)
			return sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("typeOf expects an argument of an interface type, but got %v instead.", n.Exp), !isItf)
		}
		return isExp

	case *ast.PTypeExpr:
		return t.isTypeOut(n.Typ)

	case *ast.PIsComparable:
		tt := t.TypOfExprOrType(n.Exp)
		if t.IsInterfaceType().Apply(tt) {
			return sourcebase.NoMessages()
		}
		if tt == st.SortT {
			return sourcebase.NoMessages()
		}
		return sourcebase.ErrorMessage(n, fmt.Sprintf("expected interface or type, but got an expression of type %v", tt), true)

	case *ast.PLow:
		return append(t.isExprOut(n.Exp), t.relationalPositionMessages(n)...)

	case *ast.PLowContext:
		return t.relationalPositionMessages(n)

	case *ast.PRel:
		const k = 2
		out := t.isExprOut(n.Exp)
		out = append(out, sourcebase.ErrorMessage(n,
			fmt.Sprintf("rel expressions are currently only supported if the '%s' and the '%s' flags are used.", frontend.HyperModeOptionName, frontend.EnableExperimentalHyperFeaturesOptionName),
			!configFlag(t.config.HyperMode()) || !configFlag(t.config.EnableExperimentalHyperFeatures()))...)
		out = append(out, sourcebase.ErrorMessage(n,
			fmt.Sprintf("executions are numbered from 0 to %d, but %v was provided. ", k-1, n.Lit.Lit),
			n.Lit.Lit.Sign() < 0 || big.NewInt(k).Cmp(n.Lit.Lit) <= 0)...)
		return append(out, t.relationalPositionMessages(n)...)

	case *ast.PGhostEquals:
		return t.GhostComparableTypes().Errors(typePair{t.exprType(n.Left), t.exprType(n.Right)}, expr)

	case *ast.PGhostUnequals:
		return t.GhostComparableTypes().Errors(typePair{t.exprType(n.Left), t.exprType(n.Right)}, expr)

	case *ast.POptionNone:
		return t.isTypeOut(n.T)

	case *ast.POptionSome:
		return t.isExprOut(n.Exp)

	case *ast.POptionGet:
		out := t.isExprOut(n.Exp)
		tt := t.exprType(n.Exp)
		_, isOpt := tt.(*st.OptionT)
		return append(out, sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("expected an option type, but got %v", tt), !isOpt)...)

	case *ast.PMatchExp:
		mayInit := t.IsEnclosingMayInit(n)
		clauseExprs := make([]st.Type, n.Clauses.Len())
		for i, c := range n.Clauses.Values() {
			clauseExprs[i] = t.exprType(c.GetExp())
		}
		sameTypeE := t.AllMergeableTypes().Errors(clauseExprs, n.Exp)
		var patternE []sourcebase.Message
		for _, c := range n.CaseClauses().Values() {
			if p, ok := c.Pattern.(*ast.PMatchAdt); ok {
				patternE = append(patternE, t.AssignableTo().Errors(assignTriple{t.miscType(p), t.exprType(n.Exp), mayInit}, c)...)
			} else {
				patternE = append(patternE, t.ComparableTypes().Errors(typePair{t.miscType(c.Pattern), t.exprType(n.Exp)}, c)...)
			}
		}
		pureExpE := sourcebase.ErrorMessage(n.Exp, "Expression has to be pure", !t.isPureNonStrong(n.Exp))
		var pureClauses []sourcebase.Message
		for _, c := range n.Clauses.Values() {
			pureClauses = append(pureClauses, sourcebase.ErrorMessage(c.GetExp(), "Expressions of cases have to be pure", !t.isPureNonStrong(c.GetExp()))...)
		}
		moreThanOneDfltE := sourcebase.ErrorMessage(n, "Match Expression can only have one default case", n.DefaultClauses().Len() > 1)
		out := append(sameTypeE, patternE...)
		out = append(out, sourcebase.ErrorMessage(n.Clauses, "Cases cannot be empty", n.Clauses.Len() == 0)...)
		out = append(out, pureExpE...)
		out = append(out, moreThanOneDfltE...)
		return append(out, pureClauses...)

	case ast.PGhostCollectionExp:
		return t.wellDefGhostCollectionExp(expr, n)

	case ast.PPermission:
		return sourcebase.NoMessages()

	default:
		util.Violation("unmatched ghost expression")
		return nil
	}
}

// configFlag reads an option-shaped Config value: an undefined option is off.
func configFlag(value, defined bool) bool { return defined && value }

// wellDefGhostCollectionExp is the PGhostCollectionExp case of wellDefGhostExpr.
func (t *TypeInfoImpl) wellDefGhostCollectionExp(expr ast.PGhostExpression, c ast.PGhostCollectionExp) []sourcebase.Message {
	switch n := c.(type) {
	case *ast.PElem:
		out := append(t.isExprOut(n.Left), t.isExprOut(n.Right)...)
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Right)).(type) {
		case st.GhostCollectionType:
			return append(out, t.GhostComparableTypes().Errors(typePair{t.exprType(n.Left), tt.Elem()}, expr)...)
		case *st.MapT:
			return append(out, t.GhostComparableTypes().Errors(typePair{t.exprType(n.Left), tt.Key()}, expr)...)
		case *st.AdtT:
			return out
		default:
			return append(out, sourcebase.ErrorMessage(n.Right, fmt.Sprintf("expected a ghost collection, but got %v", tt), true)...)
		}

	case *ast.PMultiplicity:
		out := append(t.isExprOut(n.Left), t.isExprOut(n.Right)...)
		leftT := t.exprType(n.Left)
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Right)).(type) {
		case st.GhostCollectionType:
			return append(out, t.ComparableTypes().Errors(typePair{leftT, tt.Elem()}, expr)...)
		default:
			return append(out, sourcebase.ErrorMessage(n.Right, fmt.Sprintf("expected a ghost collection, but got %v", tt), true)...)
		}

	case *ast.PGhostCollectionUpdate:
		mayInit := t.IsEnclosingMayInit(n)
		out := t.isExprOut(n.Col)
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Col)).(type) {
		case *st.SequenceT:
			for _, cl := range n.Clauses.Values() {
				out = append(out, t.wellDefSeqUpdClause(tt.Elem(), cl, mayInit)...)
			}
		case *st.MathMapT:
			for _, cl := range n.Clauses.Values() {
				out = append(out, t.wellDefMapUpdClause(tt.Key(), tt.Elem(), cl, mayInit)...)
			}
		default:
			out = append(out, sourcebase.ErrorMessage(n.Col, fmt.Sprintf("expected a sequence or mathematical map, but got %v", tt), true)...)
		}
		return out

	case ast.PSequenceExp:
		return t.wellDefSequenceExp(expr, n)

	case ast.PUnorderedGhostCollectionExp:
		return t.wellDefUnorderedGhostCollectionExp(n)

	default:
		util.Violation("unmatched ghost collection expression")
		return nil
	}
}

// wellDefSequenceExp is the PSequenceExp case of wellDefGhostCollectionExp.
func (t *TypeInfoImpl) wellDefSequenceExp(expr ast.PGhostExpression, s ast.PSequenceExp) []sourcebase.Message {
	switch n := s.(type) {
	case *ast.PRangeSequence:
		out := append(t.isExprOut(n.Low), t.isExprOut(n.High)...)
		lowT := t.exprType(n.Low)
		highT := t.exprType(n.High)
		_, lowInt := lowT.(*st.IntT)
		_, highInt := highT.(*st.IntT)
		out = append(out, sourcebase.ErrorMessage(n.Low, fmt.Sprintf("expected an integer, but got %v", lowT), !lowInt)...)
		return append(out, sourcebase.ErrorMessage(n.High, fmt.Sprintf("expected an integer, but got %v", highT), !highInt)...)

	case *ast.PSequenceAppend:
		out := append(t.isExprOut(n.Left), t.isExprOut(n.Right)...)
		t1 := t.exprType(n.Left)
		t2 := t.exprType(n.Right)
		_, ut1Seq := t.UnderlyingType().Apply(t1).(*st.SequenceT)
		_, ut2Seq := t.UnderlyingType().Apply(t2).(*st.SequenceT)
		out = append(out, sourcebase.ErrorMessage(n.Left, fmt.Sprintf("expected a sequence, but got %v", t1), !ut1Seq)...)
		out = append(out, sourcebase.ErrorMessage(n.Right, fmt.Sprintf("expected a sequence, but got %v", t2), !ut2Seq)...)
		return append(out, t.MergeableTypes().Errors(typePair{t1, t2}, expr)...)

	case *ast.PSequenceConversion:
		switch tt := t.exprType(n.Exp).(type) {
		case *st.SequenceT, *st.ArrayT, *st.SliceT, *st.GhostSliceT, *st.VariadicT, *st.OptionT:
			return t.isExprOut(n.Exp)
		default:
			return sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("expected an array, slice, sequence, or option type, but got %v", tt), true)
		}

	default:
		util.Violation("unmatched sequence expression")
		return nil
	}
}

// wellDefUnorderedGhostCollectionExp is the PUnorderedGhostCollectionExp case of wellDefGhostCollectionExp.
func (t *TypeInfoImpl) wellDefUnorderedGhostCollectionExp(u ast.PUnorderedGhostCollectionExp) []sourcebase.Message {
	switch n := u.(type) {
	case ast.PBinaryGhostExp:
		l, r := n.GetLeft(), n.GetRight()
		out := append(t.isExprOut(l), t.isExprOut(r)...)
		t1 := t.exprType(l)
		t2 := t.exprType(r)
		_, ut1 := t.UnderlyingType().Apply(t1).(st.GhostUnorderedCollectionType)
		_, ut2 := t.UnderlyingType().Apply(t2).(st.GhostUnorderedCollectionType)
		out = append(out, sourcebase.ErrorMessage(l, fmt.Sprintf("expected an unordered collection, but got %v", t1), !ut1)...)
		out = append(out, sourcebase.ErrorMessage(r, fmt.Sprintf("expected an unordered collection, but got %v", t2), !ut2)...)
		return append(out, t.MergeableTypes().Errors(typePair{t1, t2}, u)...)

	case *ast.PSetConversion:
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Exp)).(type) {
		case *st.SequenceT, *st.SetT, *st.OptionT:
			return t.isExprOut(n.Exp)
		default:
			return sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("expected a sequence, set or option type, but got %v", tt), true)
		}

	case *ast.PMultisetConversion:
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Exp)).(type) {
		case *st.SequenceT, *st.MultisetT, *st.OptionT:
			return t.isExprOut(n.Exp)
		default:
			return sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("expected a sequence, multiset or option type, but got %v", tt), true)
		}

	case *ast.PMapKeys:
		tt := t.UnderlyingType().Apply(t.exprType(n.Exp))
		if single, ok := t.single(tt); ok {
			switch single.(type) {
			case *st.MathMapT, *st.MapT:
				return t.isExprOut(n.Exp)
			}
		}
		return sourcebase.ErrorMessage(u, fmt.Sprintf("expected a map, but got %v", tt), true)

	case *ast.PMapValues:
		tt := t.UnderlyingType().Apply(t.exprType(n.Exp))
		if single, ok := t.single(tt); ok {
			switch single.(type) {
			case *st.MathMapT, *st.MapT:
				return t.isExprOut(n.Exp)
			}
		}
		return sourcebase.ErrorMessage(u, fmt.Sprintf("expected a map, but got %v", tt), true)

	case *ast.PMathMapConversion:
		tt := t.UnderlyingType().Apply(t.exprType(n.Exp))
		if single, ok := t.single(tt); ok {
			switch single.(type) {
			case *st.MapT:
				return t.isExprOut(n.Exp)
			}
		}
		return sourcebase.ErrorMessage(u, fmt.Sprintf("expected a map, but got a %v", tt), true)

	default:
		util.Violation("unmatched unordered ghost collection expression")
		return nil
	}
}

// relationalPositionMessages reports relational constructs (low, lowContext, rel) in positions where they have no
// single value. Scala: private[typing] def relationalPositionMessages(n: PNode): Messages.
func (t *TypeInfoImpl) relationalPositionMessages(n ast.PNode) []sourcebase.Message {
	if msg, bad := t.relationalPositionError(n); bad {
		return sourcebase.ErrorMessage(n, msg, true)
	}
	return sourcebase.NoMessages()
}

// relationalPositionError is the Scala Option[String] of relationalPositionError: (message, true) for Some.
func (t *TypeInfoImpl) relationalPositionError(n ast.PNode) (string, bool) {
	const conditionMsg = "relational expressions (low, lowContext, rel) are only supported " +
		"in assertions and in conditions of ghost if-statements, but not in conditions of non-ghost statements"
	const valuePositionMsg = "relational expressions (low, lowContext, rel) cannot be used as values of (ghost) " +
		"variables or results yet, due to a bug in Viper's SIF plugin (https://github.com/viperproject/silver/issues/950)"
	const nonHyperPureMsg = "relational expressions (low, lowContext, rel) cannot occur in " +
		"the body of a pure function or method"
	const nonHyperPureContractMsg = "relational expressions (low, lowContext, rel) are not " +
		"yet supported in the contracts of pure functions and methods"

	child := n
	for {
		parents := t.tree.Parent().Apply(child)
		if len(parents) == 0 {
			return "", false
		}
		p := parents[0]
		switch x := p.(type) {
		case *ast.PLow, *ast.PRel:
			return "relational expressions (low, lowContext, rel) cannot be nested inside 'low' or 'rel'", true
		case *ast.PInvoke:
			if containsNode(x.Args.Values(), child) {
				return "relational expressions cannot be passed as arguments to functions, methods, or predicates", true
			}
			// otherwise the guard fails and the search continues at the parent
		case *ast.PFunctionSpec:
			if d := t.tree.Parent().Apply(x); len(d) > 0 && isPureFunctionDecl(d[0]) {
				return nonHyperPureContractMsg, true
			}
			return "", false
		case *ast.PReturn:
			// we assume here that pure functions and pure methods consist of a single return stmt
			if d, ok := t.TryEnclosingFunctionOrMethod().Apply(p)(); ok && isPureMemberDecl(d) {
				return nonHyperPureMsg, true
			}
			return valuePositionMsg, true
		case *ast.PLoopSpec:
			return "", false
		case *ast.PIfClause:
			// a relational condition has the same value in all executions, so branching on it in ghost code is a case
			// split in the proof
			if x.Condition == child && t.IsEnclosingGhost().Apply(x) {
				return "", false
			}
			return conditionMsg, true
		case *ast.PAssignment, *ast.PAssignmentWithOp, *ast.PShortVarDecl, *ast.PVarDecl:
			return valuePositionMsg, true
		case *ast.PForStmt, *ast.PExpressionStmt, *ast.PSendStmt:
			return conditionMsg, true
		case ast.PStatement, ast.PMember:
			return "", false
		}
		child = p
	}
}

// containsNode reports whether node is an element of nodes. Scala's `args.contains(child)` uses the structural
// equality of the AST case classes.
func containsNode(nodes []ast.PExpression, node ast.PNode) bool {
	for _, n := range nodes {
		if n == node || stmtNodeEqual(n, node) {
			return true
		}
	}
	return false
}

// isPureFunctionDecl reports whether a declaration's spec is pure (Scala isNonHyperPure).
func isPureFunctionDecl(d ast.PNode) bool {
	switch x := d.(type) {
	case *ast.PFunctionDecl:
		return x.Spec.IsPure
	case *ast.PMethodDecl:
		return x.Spec.IsPure
	case *ast.PMethodSig:
		return x.Spec.IsPure
	default:
		return false
	}
}

// isPureMemberDecl reports whether an enclosing function or method declaration is pure.
func isPureMemberDecl(d ast.PNode) bool {
	switch x := d.(type) {
	case *ast.PFunctionDecl:
		return x.Spec.IsPure
	case *ast.PMethodDecl:
		return x.Spec.IsPure
	default:
		return false
	}
}

// relationalQuantifierMessages checks the body of a quantifier that contains a relational construct.
// Scala: private[typing] def relationalQuantifierMessages(body: PExpression): Messages.
func (t *TypeInfoImpl) relationalQuantifierMessages(body ast.PExpression) []sourcebase.Message {
	if !t.containsRelational(body) {
		return sourcebase.NoMessages()
	}
	var out []sourcebase.Message
	for _, e := range t.perExecutionParts(body) {
		out = append(out, sourcebase.ErrorMessage(e,
			"in a quantifier over a relational assertion, every "+
				fmt.Sprintf("expression outside of low and rel must have one value for all executions, but %v may ", e)+
				"differ between executions; use rel(e, i) to refer to its value in execution i", true)...)
	}
	return out
}

// containsRelational reports whether n or any of its descendants is low, lowContext or rel.
func (t *TypeInfoImpl) containsRelational(n ast.PNode) bool {
	for _, c := range append([]ast.PNode{n}, t.allChildren(n)...) {
		switch c.(type) {
		case *ast.PLow, *ast.PLowContext, *ast.PRel:
			return true
		}
	}
	return false
}

// isReferenceType reports whether values of type t refer to memory, which differs between executions.
func (t *TypeInfoImpl) isReferenceType(typ st.Type) bool {
	switch t.UnderlyingType().Apply(typ).(type) {
	case st.PointerT, *st.SliceT, *st.MapT, *st.ChannelT, *st.InterfaceT, *st.FunctionT:
		return true
	default:
		return false
	}
}

// perExecutionParts returns the maximal subexpressions of e that may have a different value in each execution.
// Scala: private def perExecutionParts(e: PExpression): Vector[PExpression].
func (t *TypeInfoImpl) perExecutionParts(e ast.PExpression) []ast.PExpression {
	sub := func(n ast.PNode) []ast.PExpression {
		var out []ast.PExpression
		for _, c := range t.tree.Child().Apply(n) {
			if ce, ok := c.(ast.PExpression); ok {
				out = append(out, t.perExecutionParts(ce)...)
			}
		}
		return out
	}
	switch n := e.(type) {
	case *ast.PLow, *ast.PLowContext, *ast.PRel:
		return nil
	// we skip the recursive check for the bodies that contain relational constructs as we check those bodies
	// when the type checker visits these quantifier expressions
	case *ast.PForall:
		if t.containsRelational(n.Body) {
			return nil
		}
		return t.perExecutionParts(n.Body)
	case *ast.PExists:
		if t.containsRelational(n.Body) {
			return nil
		}
		return t.perExecutionParts(n.Body)
	case *ast.PNamedOperand:
		switch t.Entity().Apply(n.Id).(type) {
		case *st.BoundVariable:
			return nil
		case st.Variable:
			return []ast.PExpression{n}
		default:
			return nil
		}
	case *ast.PAccess, *ast.PPredicateAccess, *ast.PDeref:
		return []ast.PExpression{e}
	case *ast.PDot:
		if r, ok := t.Resolve(n); ok {
			if fs, isField := r.(*ap.FieldSelection); isField {
				if t.isReferenceType(t.exprType(fs.Base)) || containsDeref(fs.Path) {
					return []ast.PExpression{e}
				}
				return t.perExecutionParts(fs.Base)
			}
		}
		return sub(n)
	case *ast.PIndexedExp:
		switch t.UnderlyingType().Apply(t.exprType(n.Base)).(type) {
		case *st.SliceT, *st.MapT:
			return []ast.PExpression{e}
		default:
			return sub(n)
		}
	case *ast.PInvoke:
		if r, ok := t.Resolve(n); ok {
			// domain functions and built-in functions are mathematical, like operators
			if call, isCall := r.(*ap.FunctionCall); isCall {
				switch call.Callee.(type) {
				case *ap.DomainFunction, ap.BuiltInFunctionKind:
					return sub(n)
				}
			}
			if _, isCallLike := r.(ap.FunctionLikeCall); isCallLike {
				return []ast.PExpression{e}
			}
		}
		return sub(n)
	case *ast.PUnfolding:
		return t.perExecutionParts(n.Op)
	case *ast.PLet:
		// a let-bound variable has one value if its bound value has
		oneValue := map[string]bool{}
		// Scala zip: the pairs end with the shorter side, e.g. for `let v, ok := m[k]`
		for i := 0; i < min(n.Ass.Left.Len(), n.Ass.Right.Len()); i++ {
			if len(t.perExecutionParts(n.Ass.Right.At(i))) == 0 {
				oneValue[n.Ass.Left.At(i).GetName()] = true
			}
		}
		// compute execution-dependent subexpressions for let's body and remove let-bound variables for which we know
		// that they are execution-independent
		var out []ast.PExpression
		for _, op := range t.perExecutionParts(n.Op) {
			if named, isNamed := op.(*ast.PNamedOperand); isNamed && oneValue[named.Id.Name] {
				continue
			}
			out = append(out, op)
		}
		return out
	default:
		return sub(e)
	}
}

// containsDeref reports whether a member path contains a dereference (Scala path.contains(MemberPath.Deref)).
func containsDeref(path []resolution.MemberPath) bool {
	for _, p := range path {
		if _, ok := p.(*resolution.Deref); ok {
			return true
		}
	}
	return false
}

// noExplicitPermAmountInPureMember rejects explicit permission amounts inside pure members, where they are ignored.
// Scala: private def noExplicitPermAmountInPureMember(n: PExpression, perm: PExpression).
func (t *TypeInfoImpl) noExplicitPermAmountInPureMember(n ast.PExpression, perm ast.PExpression) []sourcebase.Message {
	if _, implicit := perm.(*ast.PImplicitFullPerm); implicit {
		return sourcebase.NoMessages()
	}
	return sourcebase.ErrorMessage(n,
		"Permission amounts in accessibility predicates (acc) inside pure functions are ignored by Gobra. "+
			"Thus, they are disallowed.",
		t.IsEnclosingPureMember().Apply(n))
}

// supportedLetAssignment checks that the assignment of a let expression is supported: every variable on the left is
// bound to the expression at the same position on the right, or the comma-ok form of a map lookup is used.
// Scala: private def supportedLetAssignment(ass: PShortVarDecl): Messages.
func (t *TypeInfoImpl) supportedLetAssignment(ass *ast.PShortVarDecl) []sourcebase.Message {
	isCommaOkMapLookup := func() bool {
		if ass.Left.Len() != 2 || ass.Right.Len() != 1 {
			return false
		}
		idx, ok := ass.Right.At(0).(*ast.PIndexedExp)
		if !ok {
			return false
		}
		switch t.UnderlyingType().Apply(t.exprType(idx.Base)).(type) {
		case *st.MapT, *st.MathMapT:
			return true
		default:
			return false
		}
	}
	return sourcebase.ErrorMessage(ass,
		fmt.Sprintf("expected either as many expressions as variables or a map lookup of the form 'v, ok := m[k]', but got %v", ass),
		property.StrictAssignMode(ass.Left.Len(), ass.Right.Len()) != property.Single && !isCommaOkMapLookup())
}

// wellDefMapUpdClause checks a map update clause. Scala: private[typing] def wellDefMapUpdClause.
func (t *TypeInfoImpl) wellDefMapUpdClause(keys st.Type, values st.Type, clause *ast.PGhostCollectionUpdateClause, mayInit bool) []sourcebase.Message {
	out := append(t.isExprOut(clause.Left), t.isExprOut(clause.Right)...)
	out = append(out, t.AssignableTo().Errors(assignTriple{t.exprType(clause.Left), keys, mayInit}, clause.Left)...)
	return append(out, t.AssignableTo().Errors(assignTriple{t.exprType(clause.Right), values, mayInit}, clause.Right)...)
}

// wellDefSeqUpdClause checks a sequence update clause. Scala: private[typing] def wellDefSeqUpdClause.
func (t *TypeInfoImpl) wellDefSeqUpdClause(seqTyp st.Type, clause *ast.PGhostCollectionUpdateClause, mayInit bool) []sourcebase.Message {
	switch tt := t.exprType(clause.Left).(type) {
	case *st.IntT:
		out := append(t.isExprOut(clause.Left), t.isExprOut(clause.Right)...)
		return append(out, t.AssignableTo().Errors(assignTriple{t.exprType(clause.Right), seqTyp, mayInit}, clause.Right)...)
	default:
		return sourcebase.ErrorMessage(clause.Left, fmt.Sprintf("expected an integer type but got %v", tt), true)
	}
}

// ghostExprType returns the type of a ghost expression. Scala: private[typing] def ghostExprType(expr: PGhostExpression): Type.
func (t *TypeInfoImpl) ghostExprType(expr ast.PGhostExpression) st.Type {
	switch n := expr.(type) {
	case *ast.POld:
		return t.exprType(n.Operand)
	case *ast.PLabeledOld:
		return t.exprType(n.Operand)
	case *ast.PBefore:
		return t.exprType(n.Operand)
	case *ast.PConditional:
		if mt, ok := t.TypeMerge(t.exprType(n.Thn), t.exprType(n.Els)); ok {
			return mt
		}
		util.Violation("no common supertype found")
		return nil
	case *ast.PForall:
		return t.exprType(n.Body)
	case *ast.PExists:
		return t.exprType(n.Body)
	case *ast.PImplication:
		return t.exprType(n.Right) // implication is assertion or boolean iff its right side is
	case *ast.PLet:
		return t.exprType(n.Op)
	case *ast.PAccess, *ast.PPredicateAccess, *ast.PMagicWand:
		return st.AssertionT
	case *ast.PClosureImplements:
		return st.BooleanT
	case *ast.PTypeOf:
		return st.SortT
	case *ast.PTypeExpr:
		return st.SortT
	case *ast.PIsComparable:
		return st.BooleanT
	case *ast.PLow, *ast.PLowContext:
		return st.BooleanT
	case *ast.PRel:
		return t.exprType(n.Exp)
	case *ast.PGhostEquals, *ast.PGhostUnequals:
		return st.BooleanT
	case *ast.POptionNone:
		return st.NewOptionT(t.typeSymbType(n.T))
	case *ast.POptionSome:
		et := t.exprType(n.Exp)
		if single, ok := t.single(et); ok {
			return st.NewOptionT(single)
		}
		util.Violation(fmt.Sprintf("expected a single type, but got %v", et))
		return nil
	case *ast.POptionGet:
		switch tt := t.exprType(n.Exp).(type) {
		case *st.OptionT:
			return tt.Elem()
		default:
			util.Violation(fmt.Sprintf("expected an option type, but got %v", tt))
			return nil
		}
	case *ast.PMatchExp:
		if n.Clauses.Len() == 0 {
			util.Violation(fmt.Sprintf("expected that match exp always has a clause, but found none: %v.", n))
		}
		clauseTypes := make([]st.Type, n.Clauses.Len())
		for i, c := range n.Clauses.Values() {
			clauseTypes[i] = t.exprType(c.GetExp())
		}
		mt, ok := t.TypeMergeAll(clauseTypes)
		if !ok {
			panic("None.get") // Scala Option.get on None
		}
		return mt
	case ast.PGhostCollectionExp:
		return t.ghostCollectionExprType(n)
	case ast.PPermission:
		return st.PermissionT
	default:
		util.Violation("unmatched ghost expression type")
		return nil
	}
}

// ghostCollectionExprType is the PGhostCollectionExp case of ghostExprType.
func (t *TypeInfoImpl) ghostCollectionExprType(c ast.PGhostCollectionExp) st.Type {
	switch n := c.(type) {
	// The result of integer ghost expressions is unbounded (UntypedConst)
	case *ast.PMultiplicity:
		return st.NewIntT(t.config.TypeBounds().UntypedConst)
	case *ast.PElem:
		return st.BooleanT
	case *ast.PGhostCollectionUpdate:
		return t.exprType(n.Col)
	case ast.PSequenceExp:
		return t.sequenceExprType(n)
	case ast.PUnorderedGhostCollectionExp:
		return t.unorderedGhostCollectionExprType(n)
	default:
		util.Violation("unmatched ghost collection expression type")
		return nil
	}
}

// sequenceExprType is the PSequenceExp case of ghostExprType.
func (t *TypeInfoImpl) sequenceExprType(s ast.PSequenceExp) st.Type {
	switch n := s.(type) {
	case *ast.PRangeSequence:
		return st.NewSequenceT(st.NewIntT(t.config.TypeBounds().UntypedConst))
	case *ast.PSequenceAppend:
		lType := t.exprType(n.Left)
		rType := t.exprType(n.Right)
		if seq, ok := t.TypeMerge(lType, rType); ok {
			return seq
		}
		util.Violation(fmt.Sprintf("types %v and %v cannot be merged.", lType, rType))
		return nil
	case *ast.PSequenceConversion:
		switch tt := t.exprType(n.Exp).(type) {
		case *st.SequenceT:
			return tt
		case *st.ArrayT:
			return st.NewSequenceT(tt.Elem())
		case *st.SliceT:
			return st.NewSequenceT(tt.Elem())
		case *st.GhostSliceT:
			return st.NewSequenceT(tt.Elem())
		case *st.VariadicT:
			return st.NewSequenceT(tt.Elem())
		case *st.OptionT:
			return st.NewSequenceT(tt.Elem())
		default:
			util.Violation(fmt.Sprintf("expected an array, slice, sequence or option type, but got %v", tt))
			return nil
		}
	default:
		util.Violation("unmatched sequence expression type")
		return nil
	}
}

// unorderedGhostCollectionExprType is the PUnorderedGhostCollectionExp case of ghostExprType.
func (t *TypeInfoImpl) unorderedGhostCollectionExprType(u ast.PUnorderedGhostCollectionExp) st.Type {
	switch n := u.(type) {
	case ast.PBinaryGhostExp:
		if _, isSubset := n.(*ast.PSubset); isSubset {
			return st.BooleanT
		}
		return t.exprType(n.GetLeft())
	case *ast.PSetConversion:
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Exp)).(type) {
		case st.GhostCollectionType:
			return st.NewSetT(tt.Elem())
		case *st.OptionT:
			return st.NewSetT(tt.Elem())
		default:
			util.Violation(fmt.Sprintf("expected a sequence, set, multiset or option type, but got %v", tt))
			return nil
		}
	case *ast.PMultisetConversion:
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Exp)).(type) {
		case st.GhostCollectionType:
			return st.NewMultisetT(tt.Elem())
		case *st.OptionT:
			return st.NewMultisetT(tt.Elem())
		default:
			util.Violation(fmt.Sprintf("expected a sequence, set, multiset or option type, but got %v", tt))
			return nil
		}
	case *ast.PMapKeys:
		under := t.UnderlyingType().Apply(t.exprType(n.Exp))
		single, _ := t.single(under) // nil, hence the default case, when Scala's Single does not match
		switch tt := single.(type) {
		case *st.MathMapT:
			return st.NewSetT(tt.Key())
		case *st.MapT:
			return st.NewSetT(tt.Key())
		default:
			util.Violation(fmt.Sprintf("expected a map, but got %v", under))
			return nil
		}
	case *ast.PMapValues:
		under := t.UnderlyingType().Apply(t.exprType(n.Exp))
		single, _ := t.single(under) // nil, hence the default case, when Scala's Single does not match
		switch tt := single.(type) {
		case *st.MathMapT:
			return st.NewSetT(tt.Elem())
		case *st.MapT:
			return st.NewSetT(tt.Elem())
		default:
			util.Violation(fmt.Sprintf("expected a map, but got %v", under))
			return nil
		}
	case *ast.PMathMapConversion:
		switch tt := t.UnderlyingType().Apply(t.exprType(n.Exp)).(type) {
		case *st.MapT:
			return st.NewMathMapT(tt.Key(), tt.Elem())
		default:
			util.Violation(fmt.Sprintf("expected a map but got %v", tt))
			return nil
		}
	default:
		util.Violation("unmatched unordered ghost collection expression type")
		return nil
	}
}

// isPureExpr determines whether expr is a (strongly) pure expression in the standard separation logic sense.
// Scala: def isPureExpr(expr: PExpression): Messages.
func (t *TypeInfoImpl) isPureExpr(expr ast.PExpression) []sourcebase.Message {
	return sourcebase.ErrorMessage(expr,
		fmt.Sprintf("expected pure expression without permissions, but got %v", expr),
		!t.isPureExprAttrFn(expr))
}

// isWeaklyPureExpr determines whether expr is weakly pure: pure in the separation logic sense but allowed to
// contain (accessibility) predicates. Scala: def isWeaklyPureExpr(expr: PExpression): Messages.
func (t *TypeInfoImpl) isWeaklyPureExpr(expr ast.PExpression) []sourcebase.Message {
	return sourcebase.ErrorMessage(expr,
		fmt.Sprintf("expected pure expression, but got '%v'", expr),
		!t.isWeaklyPureExprAttrFn(expr))
}

// isPureNonStrong is Scala isPure(expr)(strong = false).
func (t *TypeInfoImpl) isPureNonStrong(expr ast.PExpression) bool {
	return t.isPure(expr, false)
}

// isPureExprAttrFn is the attr-cached isPure(_)(true).
func (t *TypeInfoImpl) isPureExprAttrFn(expr ast.PExpression) bool {
	return t.isPureExprCached().Apply(expr)
}

// isWeaklyPureExprAttrFn is the attr-cached isPure(_)(false).
func (t *TypeInfoImpl) isWeaklyPureExprAttrFn(expr ast.PExpression) bool {
	return t.isWeaklyPureExprCached().Apply(expr)
}

// isPure determines purity of expr. When strong is true it tests strong purity (no side effects on the shared
// state), otherwise weak purity (predicates are allowed). Scala: private def isPure(expr)(strong: Boolean): Boolean.
func (t *TypeInfoImpl) isPure(expr ast.PExpression, strong bool) bool {
	go_ := func(e ast.PExpression) bool { return t.isPure(e, strong) }
	switch n := expr.(type) {
	case *ast.PNamedOperand:
		return t.isPureId(n.Id, strong)
	case *ast.PBlankIdentifier:
		return true
	// resolved into PCompositeLit/PPredConstructor before type-checking; unreachable here
	case *ast.PCompositeLitOrPredConstructor:
		util.Violation(fmt.Sprintf("unresolved literal/predicate-constructor ambiguity: %v", n))
		return false
	case *ast.PMagicWand:
		return !strong
	case *ast.PClosureImplements:
		return true
	case *ast.PBoolLit, *ast.PIntLit, *ast.PNilLit, *ast.PStringLit, *ast.PFloatLit:
		return true
	case *ast.PIota:
		return true
	// Might change at some point
	case *ast.PInvoke:
		return t.isPureInvoke(n, strong)
	case *ast.PDot:
		if e, _ := t.ExprOrType(n.Base); e != nil {
			return go_(e) && t.isPureId(n.Id, strong)
		}
		return t.isPureId(n.Id, strong) // Maybe replace with a violation
	case *ast.PReference:
		return go_(n.Operand)
	case *ast.PDeref:
		if r, ok := t.Resolve(n); ok {
			if p, isDeref := r.(*ap.Deref); isDeref {
				return go_(p.Base)
			}
		}
		return true
	case *ast.PNegation:
		return go_(n.Operand)
	case *ast.PBitNegation:
		return go_(n.Operand)
	case ast.PBinaryExp:
		return t.asExprForall(n.GetLeft(), go_) && t.asExprForall(n.GetRight(), go_) && isPureBinaryOp(n)
	case *ast.PUnfolding:
		return true
	case *ast.PAsserting:
		return true // the well-definedness check makes sure that the body sub-expression is pure.
	case *ast.PLet:
		return true // the well-definedness check makes sure that both sub-expressions are pure.
	case *ast.POld, *ast.PLabeledOld, *ast.PBefore:
		return true
	case *ast.PForall:
		return go_(n.Body)
	case *ast.PExists:
		// The type checker currently enforces that all existential quantifiers must be strongly pure, so we wouldn't
		// need to recurse here. Nonetheless, this implementation is safer in case that ever changes.
		return go_(n.Body)
	case *ast.PConditional:
		return go_(n.Cond) && go_(n.Thn) && go_(n.Els)
	case *ast.PImplication:
		return go_(n.Left) && go_(n.Right)
	case *ast.PLength:
		return go_(n.Exp)
	case *ast.PCapacity:
		return go_(n.Exp)
	case *ast.PGhostEquals:
		return go_(n.Left) && go_(n.Right)
	case *ast.PGhostUnequals:
		return go_(n.Left) && go_(n.Right)
	case ast.PGhostCollectionExp:
		return t.isPureGhostCollection(n, go_, strong)
	case *ast.PAccess, *ast.PPredicateAccess:
		return !strong
	case *ast.PPredConstructor:
		for _, a := range n.Args.Values() {
			if a.IsDefined() && !go_(a.Get()) {
				return false
			}
		}
		return true
	case *ast.PTypeAssertion:
		return go_(n.Base)
	case *ast.PTypeOf:
		return go_(n.Exp)
	case *ast.PTypeExpr:
		return true
	case *ast.PIsComparable:
		return t.asExprForall(n.Exp, go_)
	case *ast.PLow:
		return go_(n.Exp)
	case *ast.PLowContext:
		return true
	case *ast.PRel:
		return go_(n.Exp)
	case *ast.PCompositeLit:
		return t.isPureCompositeLit(n)
	case *ast.POptionNone:
		return true
	case *ast.POptionSome:
		return go_(n.Exp)
	case *ast.POptionGet:
		return go_(n.Exp)
	case *ast.PMake, *ast.PNew:
		return false
	case *ast.PFunctionLit:
		return true
	// Others
	case *ast.PReceive:
		return false
	case *ast.PUnpackSlice:
		return go_(n.Elem)
	case *ast.PFullPerm, *ast.PImplicitFullPerm, *ast.PNoPerm, *ast.PWildcardPerm:
		return true
	case *ast.PMatchExp:
		if !go_(n.Exp) {
			return false
		}
		for _, c := range n.Clauses.Values() {
			if !go_(c.GetExp()) {
				return false
			}
		}
		return true
	case *ast.PSliceExp:
		if !go_(n.Base) {
			return false
		}
		for _, x := range []ast.SourceAstOption[ast.PExpression]{n.Low, n.High, n.Cap} {
			if x.IsDefined() && !go_(x.Get()) {
				return false
			}
		}
		return true
	case *ast.PIndexedExp:
		return go_(n.Base) && go_(n.Index)
	default:
		util.Violation(fmt.Sprintf("unmatched expression in isPure: %T", expr))
		return false
	}
}

// isPureBinaryOp is the Scala match on PBinaryExp classes that are pure operators.
func isPureBinaryOp(x ast.PBinaryExp) bool {
	switch x.(type) {
	case *ast.PEquals, *ast.PUnequals,
		*ast.PAnd, *ast.POr,
		*ast.PLess, *ast.PAtMost, *ast.PGreater, *ast.PAtLeast,
		*ast.PAdd, *ast.PSub, *ast.PMul, *ast.PMod, *ast.PDiv,
		*ast.PShiftLeft, *ast.PShiftRight, *ast.PBitAnd,
		*ast.PBitOr, *ast.PBitXor, *ast.PBitClear:
		return true
	default:
		return false
	}
}

// asExprForall is Scala asExpr(x).forall(go): true when x is not an expression (vacuous) or go holds for it.
func (t *TypeInfoImpl) asExprForall(x ast.PExpressionOrType, go_ func(ast.PExpression) bool) bool {
	e, ok := t.AsExpr(x)
	return !ok || go_(e)
}

// isPureInvoke is the PInvoke case of isPure: the Scala match on (exprOrType(n.base), resolve(n)).
func (t *TypeInfoImpl) isPureInvoke(n *ast.PInvoke, strong bool) bool {
	go_ := func(e ast.PExpression) bool { return t.isPure(e, strong) }
	callee, _ := t.ExprOrType(n.Base)
	resolved, ok := t.Resolve(n)
	if !ok {
		return false
	}
	if callee == nil { // Right(_)
		if p, isConversion := resolved.(*ap.Conversion); isConversion {
			return !t.IsEffectfulConversion(p) && go_(p.Arg)
		}
		return false
	}
	switch p := resolved.(type) { // Left(callee)
	case *ap.FunctionCall:
		if !go_(callee) {
			return false
		}
		for _, a := range p.Args() {
			if !go_(a) {
				return false
			}
		}
		return isPureFunctionKind(p.Callee)
	case *ap.ClosureCall:
		// n.Spec is defined whenever Resolve returns a closure call (Scala n.spec.get)
		spec, ok := t.Resolve(n.Spec.Get().Func)
		if !ok {
			return false
		}
		target, isTarget := spec.(ap.ClosureSpecTarget)
		if !isTarget {
			return false
		}
		// ap.ClosureSpecTarget narrows symb to st.ClosureSpecTarget in Scala; GetSymb returns st.Regular
		if !target.GetSymb().(st.ClosureSpecTarget).IsPure() || !go_(callee) {
			return false
		}
		for _, a := range n.Args.Values() {
			if !go_(a) {
				return false
			}
		}
		return true
	case *ap.PredicateCall:
		return !strong
	case *ap.PredExprInstance:
		return !strong
	default:
		return false
	}
}

// isPureFunctionKind is the purity of a resolved callee (Scala match on the ap.FunctionKind case classes).
func isPureFunctionKind(f ap.FunctionKind) bool {
	switch x := f.(type) {
	case *ap.Function:
		return x.Symb.IsPure()
	case *ap.Closure:
		return x.Symb.IsPure()
	case *ap.DomainFunction:
		return true
	case *ap.ReceivedMethod:
		return x.Symb.IsPure()
	case *ap.ImplicitlyReceivedInterfaceMethod:
		return x.Symb.IsPure()
	case *ap.MethodExpr:
		return x.Symb.IsPure()
	case *ap.BuiltInReceivedMethod:
		return x.Symb.IsPure()
	case *ap.BuiltInMethodExpr:
		return x.Symb.IsPure()
	case *ap.BuiltInFunction:
		return x.Symb.IsPure()
	default:
		// ap.FunctionKind is sealed in Scala; an unmatched kind is a MatchError there
		util.Violation(fmt.Sprintf("unmatched function kind in isPure: %T", f))
		return false
	}
}

// isPureGhostCollection is the PGhostCollectionExp case of isPure.
func (t *TypeInfoImpl) isPureGhostCollection(c ast.PGhostCollectionExp, go_ func(ast.PExpression) bool, strong bool) bool {
	switch n := c.(type) {
	case ast.PBinaryGhostExp:
		return go_(n.GetLeft()) && go_(n.GetRight())
	case *ast.PSequenceConversion:
		return go_(n.Exp)
	case *ast.PSetConversion:
		return go_(n.Exp)
	case *ast.PMultisetConversion:
		return go_(n.Exp)
	case *ast.PRangeSequence:
		return go_(n.Low) && go_(n.High)
	case *ast.PGhostCollectionUpdate:
		if !go_(n.Col) {
			return false
		}
		for _, cl := range n.Clauses.Values() {
			if !t.isPureGhostColUpdClause(cl) {
				return false
			}
		}
		return true
	case *ast.PMapKeys:
		return go_(n.Exp)
	case *ast.PMapValues:
		return go_(n.Exp)
	case *ast.PMathMapConversion:
		return go_(n.Exp)
	default:
		util.Violation(fmt.Sprintf("unmatched ghost collection in isPure: %T (strong=%t)", c, strong))
		return false
	}
}

// isPureCompositeLit is the PCompositeLit case of isPure.
func (t *TypeInfoImpl) isPureCompositeLit(n *ast.PCompositeLit) bool {
	if _, isImplicitSize := n.Typ.(*ast.PImplicitSizeArrayType); isImplicitSize {
		return true
	}
	// Scala: case UnderlyingPType(t: PLiteralType)
	if typ, isType := n.Typ.(ast.PType); isType {
		if under, ok := t.UnderlyingTypeP(typ); ok {
			if lt, isLiteralType := under.(ast.PLiteralType); isLiteralType {
				return isPureLiteralType(lt)
			}
		}
	}
	// the type system should already have rejected composite literals whose underlying type is not a valid
	// literal type.
	util.Violation(fmt.Sprintf("Unexpected literal type %v", n.Typ))
	return false
}

// isPureLiteralType is the match of the PCompositeLit case on the underlying literal type.
func isPureLiteralType(lt ast.PLiteralType) bool {
	switch g := lt.(type) {
	case ast.PGhostLiteralType:
		switch g.(type) {
		case *ast.PGhostSliceType:
			return false
		case *ast.PAdtType, *ast.PDomainType, *ast.PMathematicalMapType,
			*ast.PMultisetType, *ast.POptionType, *ast.PSequenceType, *ast.PSetType:
			return true
		case *ast.PExplicitGhostStructType:
			return true
		default: // PGhostPointerType, PPredType
			// there are no composite literals of these types
			util.Violation(fmt.Sprintf("Unexpected literal type %v", g))
			return false
		}
	case *ast.PArrayType, *ast.PStructType:
		return true
	case *ast.PMapType, *ast.PSliceType:
		return false
	default: // PDot, PNamedOperand
		// UnderlyingPType should never return any of these types
		util.Violation(fmt.Sprintf("Unexpected underlying type %v", lt))
		return false
	}
}

// isPureGhostColUpdClause checks both sides of a ghost collection update clause.
func (t *TypeInfoImpl) isPureGhostColUpdClause(clause *ast.PGhostCollectionUpdateClause) bool {
	return t.isPureExprAttrFn(clause.Left) && t.isPureExprAttrFn(clause.Right)
}

// isPureId reports whether an identifier denotes a pure entity. Scala: private def isPureId(id, strong).
func (t *TypeInfoImpl) isPureId(id ast.PIdnNode, strong bool) bool {
	switch e := t.Entity().Apply(id).(type) {
	case st.Constant, st.Variable, *st.Field, *st.Embbed:
		return true
	// functions and method constants are always pure; the pureness of invocations is checked separately
	case *st.Function, st.Method, *st.Closure:
		return true
	case *st.BuiltInFunction:
		return e.IsPure()
	case *st.BuiltInMethod:
		return e.IsPure()
	case st.Predicate, *st.BuiltInFPredicate, *st.BuiltInMPredicate:
		return !strong
	case *st.DomainFunction:
		return true
	case st.AdtMember:
		return true
	default:
		return false
	}
}

// isPureExprCached is the lazy attr isPureExprAttr: attr[PExpression, Boolean] { isPure(_)(true) }.
func (t *TypeInfoImpl) isPureExprCached() *sourcebase.CachedAttribute[ast.PExpression, bool] {
	return lazyGhostAttr(t, &t.ghostTyping.isPureExpr, "isPureExprAttr", func(e ast.PExpression) bool {
		return t.isPure(e, true)
	})
}

// isWeaklyPureExprCached is the lazy attr isWeaklyPureExprAttr: attr[PExpression, Boolean] { isPure(_)(false) }.
func (t *TypeInfoImpl) isWeaklyPureExprCached() *sourcebase.CachedAttribute[ast.PExpression, bool] {
	return lazyGhostAttr(t, &t.ghostTyping.isWeaklyPureExpr, "isWeaklyPureExprAttr", func(e ast.PExpression) bool {
		return t.isPure(e, false)
	})
}

// validTriggers checks the validity of triggers. The Scala check is disabled upstream (TODO: too restrictive),
// so it returns no messages. Scala: private def validTriggers(vars, triggers): Messages.
func (t *TypeInfoImpl) validTriggers(vars ast.SourceBoundVariablesVector, triggers ast.SourceTriggerListVector) []sourcebase.Message {
	_ = vars
	_ = triggers
	// TODO upstream: the validity checks for triggers are disabled because they are too restrictive.
	return sourcebase.NoMessages()
}

// combineTriggerResultsPair composes two results of validTriggerPattern into one.
// Scala: @unused private def combineTriggerResults(p1, p2).
func combineTriggerResultsPair(p1, p2 triggerResult) triggerResult {
	return triggerResult{Vars: append(append([]string{}, p1.Vars...), p2.Vars...), Msgs: append(append([]sourcebase.Message{}, p1.Msgs...), p2.Msgs...)}
}

// combineTriggerResultsAll composes a sequence of results of validTriggerPattern into one.
// Scala: @unused private def combineTriggerResults(xs: Vector[(Vector[String], Messages)]).
func combineTriggerResultsAll(xs []triggerResult) triggerResult {
	acc := triggerResult{}
	for _, x := range xs {
		acc = combineTriggerResultsPair(acc, x)
	}
	return acc
}

// triggerResult is the Scala (Vector[String], Messages) pair returned by validTriggerPattern.
type triggerResult struct {
	Vars []string
	Msgs []sourcebase.Message
}

// validTriggerPattern determines whether expr is a valid trigger pattern. It returns the identifiers occurring
// freely in expr, and error messages (empty when expr is a valid trigger pattern).
// Scala: @unused private def validTriggerPattern(expr: PExpression): (Vector[String], Messages).
func (t *TypeInfoImpl) validTriggerPattern(expr ast.PExpression) triggerResult {
	goEorT := func(node ast.PExpressionOrType) triggerResult {
		switch n := node.(type) {
		case *ast.PDeref:
			return t.validTriggerPatternOf(n.Base)
		case ast.PExpression:
			return t.validTriggerPattern(n)
		default:
			return triggerResult{}
		}
	}
	switch n := expr.(type) {
	case *ast.PDot:
		return goEorT(n.Base)
	case *ast.PInvoke:
		res1 := goEorT(n.Base)
		var args []triggerResult
		for _, a := range n.Args.Values() {
			args = append(args, t.validTriggerPattern(a))
		}
		return combineTriggerResultsPair(res1, combineTriggerResultsAll(args))
	case *ast.PNamedOperand:
		return triggerResult{Vars: []string{n.Id.Name}}
	}
	return triggerResult{Msgs: sourcebase.ErrorMessage(expr, fmt.Sprintf("invalid trigger pattern '%v'", expr), true)}
}

// validTriggerPatternOf is validTriggerPattern applied to a node that is an expression.
func (t *TypeInfoImpl) validTriggerPatternOf(node ast.PExpressionOrType) triggerResult {
	if e, ok := node.(ast.PExpression); ok {
		return t.validTriggerPattern(e)
	}
	return triggerResult{}
}

// validTrigger determines whether trigger is a valid and consistent trigger: every trigger expression must be a
// valid trigger pattern, and every bound variable must occur in the trigger.
// Scala: @unused private def validTrigger(boundVars, trigger): Messages.
func (t *TypeInfoImpl) validTrigger(boundVars ast.SourceBoundVariablesVector, trigger *ast.PTrigger) []sourcebase.Message {
	var results []triggerResult
	for _, e := range trigger.Exps.Values() {
		results = append(results, t.validTriggerPattern(e))
	}
	all := combineTriggerResultsAll(results)
	used := map[string]bool{}
	for _, v := range all.Vars {
		used[v] = true
	}
	out := all.Msgs
	for _, v := range boundVars.Values() {
		if !used[v.Id.Name] {
			out = append(out, sourcebase.ErrorMessage(v, fmt.Sprintf("consistency error: variable '%v' is not mentioned in the trigger pattern '%v'", v.Id, trigger), true)...)
		}
	}
	return out
}
