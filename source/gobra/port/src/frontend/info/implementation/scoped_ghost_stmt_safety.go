// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostStmtTyping.scala, wellDefGhostStmt and wellDefFoldable.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

// scopedGhostStmtLocalIn is the local PGhostStatement arm of wellDefStmt.
// The outer same-owner attribute is responsible for child validity.
func (o *scopedLocalTypingOwner) scopedGhostStmtLocalIn(s *sourcebase.AttributeScope, n ast.PGhostStatement) []sourcebase.Message {
	switch x := n.(type) {
	case *ast.PExplicitGhostStatement:
		_, ghostifiable := x.Actual.(ast.PGhostifiableStatement)
		return sourceGhostError(x, "ghost error: expected ghostifiable statement", !ghostifiable).values()
	case *ast.PAssert:
		return o.AssignableToSpecIn(s, x.Exp)
	case *ast.PRefute:
		return o.AssignableToSpecIn(s, x.Exp)
	case *ast.PExhale:
		return o.AssignableToSpecIn(s, x.Exp)
	case *ast.PAssume:
		return o.AssignableToSpecIn(s, x.Exp)
	case *ast.PInhale:
		return o.AssignableToSpecIn(s, x.Exp)
	case *ast.PFold:
		return o.scopedFoldableIn(s, x.Exp)
	case *ast.PUnfold:
		return o.scopedFoldableIn(s, x.Exp)
	case *ast.PAssertByProof:
		return sourceGhostError(x, "`assert P by { ... }` is currently not supported (cf. Gobra #1000). Use `assert P by contra { ... }` instead.", true).values()
	case *ast.PAssertByContra:
		out := o.typeSafety.isExpr.OutIn(s, x.Exp)
		out = scopedAppendMessages(out, o.IsPureExprIn(s, x.Exp))
		return scopedAppendMessages(out, o.scopedGhostStmtComparableIn(s, x.Exp, o.ExprTypeIn(s, x.Exp), st.BooleanT))
	case *ast.POpenDupPkgInv:
		occursInInit:=o.mayInit.MayInitIn(s,x)
        return sourceGhostError(x,"Opening the package invariant in a function that may execute during initialization is not allowed.",occursInInit).values()
	case *ast.PPackageWand:
		out := o.AssignableToSpecIn(s, x.Wand)
		// Scala's optBlock.forall applies to the block itself, not its statements.
		ghostifiable := true
		if x.ProofScript.IsDefined() {
			proof := x.ProofScript.Get()
			if proof==nil { // Scala null.isInstanceOf[PGhostifiableStatement] is false.
				ghostifiable=false
			} else {
				_,ghostifiable=any(proof).(ast.PGhostifiableStatement)
			}
		}
		return scopedAppendMessages(out, sourceGhostError(x, "ghost error: expected ghostifiable statement", !ghostifiable).values())
	case *ast.PApplyWand:
		return o.AssignableToSpecIn(s, x.Wand)
	case *ast.PMatchStatement:
		mayInit := o.mayInit.MayInitIn(s, x)
		out := sourcebase.NoMessages()
		for _, c := range x.Clauses.Values() {
			if p, ok := c.Pattern.(*ast.PMatchAdt); ok {
				out = scopedAppendMessages(out, sourceAssignmentPropertyMessages(c,o.assignability.SourceAssignableResultIn(s,o.MiscTypeIn(s,p),o.ExprTypeIn(s,x.Exp),mayInit)).values())
			} else {
				out = scopedAppendMessages(out, o.scopedGhostStmtComparableIn(s, c, o.MiscTypeIn(s, c.Pattern), o.ExprTypeIn(s, x.Exp)))
			}
		}
		return scopedAppendMessages(out, o.IsPureExprIn(s, x.Exp))
	case *ast.PAssignSuchThat:
		out := o.typeSafety.isExpr.OutIn(s, x.Cond)
		out = scopedAppendMessages(out, o.scopedGhostStmtComparableIn(s, x.Cond, o.ExprTypeIn(s, x.Cond), st.BooleanT))
		return scopedAppendMessages(out, o.IsPureExprIn(s, x.Cond))
	default:
		panic(fmt.Sprintf("unmatched ghost statement %T", n))
	}
}

func (o *scopedLocalTypingOwner) scopedGhostStmtComparableIn(s *sourcebase.AttributeScope, n ast.PNode, left, right st.Type) []sourcebase.Message {
	return sourceAssignmentPropertyMessages(n,o.sourceComparableTypesResultIn(s,left,right)).values()
}

func (o *scopedLocalTypingOwner) scopedFoldableIn(s *sourcebase.AttributeScope, acc *ast.PPredicateAccess) []sourcebase.Message {
	pattern, _ := o.ambiguity.ResolveIn(s, acc.Pred)
	switch p := pattern.(type) {
	case *ap.PredExprInstance:
		label:=fmt.Sprintf("expected a predicate constructor, but got %v", acc.Pred.Base)
        _, constructor := acc.Pred.Base.(*ast.PPredConstructor)
        return sourceGhostError(acc,label,!constructor).values()
	case *ap.PredicateCall:
		switch pred := p.Predicate.(type) {
		case ap.SymbolicPredicateKind:
			var abstract bool
			switch symb := pred.GetSymb().(type) {
			case *st.FPredicate:
				abstract = !symb.Decl.Body.IsDefined()
			case *st.MPredicateImpl:
				abstract = !symb.Decl.Body.IsDefined()
			case *st.MPredicateSpec:
				// Interface predicate bodies are chosen dynamically.
				abstract = false
			default:
				panic(fmt.Sprintf("unmatched symbolic predicate %T", symb))
			}
			return sourceGhostError(acc, "abstract predicates are not foldable", abstract).values()
		case ap.BuiltInPredicateKind:
			builtIn := pred.GetSymb().(st.BuiltInEntity)
			return sourceGhostError(acc, "abstract predicates are not foldable", builtIn.Tag().(st.BuiltInPredicateTag).IsAbstract()).values()
		case *ap.PredExprInstance:
			return sourceGhostError(acc, "predicate expression calls are not foldable", true).values()
		default:
			panic(fmt.Sprintf("unmatched predicate kind %T", pred))
		}
	default:
		return sourceGhostError(acc, "unexpected predicate access", true).values()
	}
}
