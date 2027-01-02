// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala and Executability.scala.
package implementation

import (
    "gobra-direct/frontend/info/implementation/property"
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// newScopedStmtWellDef owns the single statement validity cache.
// uncovered must be replaced/composed with real scoped producers before
// source-complete integration. A false result never admits the statement.
func newScopedStmtWellDef(o *scopedLocalTypingOwner, uncovered sourcebase.ScopedPartial[ast.PActualStatement, []sourcebase.Message]) ScopedWellDefinedness[ast.PStatement] {
	return scopedStmtWellDefMemo(o, scopedStmtValidityCompute(o, uncovered))
}

// newScopedStmtWellDefWithClosure replaces, rather than wraps or duplicates,
// the ordinary constructor allocation. A coverage gap remains technical.
func newScopedStmtWellDefWithClosure(o *scopedLocalTypingOwner,
	uncovered sourcebase.ScopedPartial[ast.PActualStatement, []sourcebase.Message],
	proof *scopedClosureImplProofRule, record func(*sourcebase.AttributeScope, scopedStmtTechnicalIssue),
) ScopedWellDefinedness[ast.PStatement] {
	return scopedStmtWellDefMemo(o, scopedClosureProofStmtCheck(proof, record, scopedStmtValidityCompute(o, uncovered)))
}

func scopedStmtWellDefMemo(o *scopedLocalTypingOwner, compute sourcebase.ScopedEval[ast.PStatement, ValidityMessages]) ScopedWellDefinedness[ast.PStatement] {
	return ScopedWellDefWithValidity("wellDefStmt",
		func(s *sourcebase.AttributeScope, n ast.PStatement) bool {
			return o.children.visitChildren(s, n)
		}, compute)
}

func scopedStmtValidityCompute(o *scopedLocalTypingOwner,
	uncovered sourcebase.ScopedPartial[ast.PActualStatement, []sourcebase.Message],
) sourcebase.ScopedEval[ast.PStatement, ValidityMessages] {
	return func(s *sourcebase.AttributeScope, n ast.PStatement) ValidityMessages {
		switch x := n.(type) {
		case ast.PActualStatement:
			if out, handled := o.scopedActualStmtLocalIn(s, x); handled {
				return LocalMessages{Messages: out}
			}
			if uncovered != nil {
				if out, handled := uncovered(s, x); handled {
					return LocalMessages{Messages: out}
				}
			}
			// Original StmtTyping fallback is a violation, not a user
            // verification diagnostic or a successful local result.
            util.Violation(fmt.Sprintf("%v was not handled",x))
            return nil // unreachable
		case ast.PGhostStatement:
			return LocalMessages{Messages: o.scopedGhostStmtLocalIn(s, x)}
		default:
			panic(fmt.Sprintf("unmatched statement %T", n))
		}
	}
}

func (o *scopedLocalTypingOwner) scopedActualStmtLocalIn(s *sourcebase.AttributeScope, n ast.PActualStatement) ([]sourcebase.Message, bool) {
	switch x := n.(type) {
	case *ast.PExpressionStmt:
		return o.scopedExecutableStmtIn(s, x, x.Exp), true
	case *ast.PGoStmt:
		return o.scopedExecutableStmtIn(s, x, x.Exp), true
	case *ast.PDeferStmt:
		switch e := x.Exp.(type) {
		case ast.PExpression:
			return o.scopedExecutableStmtIn(s, x, e), true
		case *ast.PUnfold, *ast.PFold:
			return sourcebase.NoMessages(), true
		default:
			return nil, false
		}
	case *ast.PSendStmt:
		mayInit := o.mayInit.MayInitIn(s, x)
		out := scopedAppendMessages(o.typeSafety.isExpr.OutIn(s, x.Channel), o.typeSafety.isExpr.OutIn(s, x.Msg))
		channel, msg := o.ExprTypeIn(s, x.Channel), o.ExprTypeIn(s, x.Msg)
		if ch, ok := channel.(*st.ChannelT); ok {
            elem,mod:=ch.Elem(),ch.Mod()
            if mod==st.Bi || mod==st.Send {
                return scopedAppendMessages(out,sourceAssignmentPropertyMessages(x,o.assignability.SourceAssignableResultIn(s,msg,elem,mayInit)).values()),true
            }
        }
		return scopedAppendMessages(out, sourceGhostError(x,fmt.Sprintf("type error: got %v but expected send-permitting channel",channel),true).values()), true
	case *ast.PIfStmt:
		out := sourcebase.NoMessages()
		for _, c := range x.Ifs.Values() {
			out = scopedAppendMessages(out, o.typeSafety.isExpr.OutIn(s, c.Condition))
			condition := o.ExprTypeIn(s, c.Condition)
			out = scopedAppendMessages(out, sourceAssignmentPropertyMessages(c,o.assignability.SourceAssignableResultIn(s,condition,st.BooleanT,o.mayInit.MayInitIn(s,c))).values())
		}
		return out, true
	case *ast.POutline:
		return o.scopedOutlineStmtIn(x), true
	case *ast.PLabeledStmt, *ast.PBlock, *ast.PSeq, *ast.PEmptyStmt:
		return sourcebase.NoMessages(), true
	default:
		return nil, false
	}
}

func (o *scopedLocalTypingOwner) scopedExecutableStmtIn(s *sourcebase.AttributeScope, n ast.PNode, exp ast.PExpression) []sourcebase.Message {
	out := o.typeSafety.isExpr.OutIn(s, exp)
	executable := false
	switch e := exp.(type) {
	case *ast.PInvoke:
		resolved, _ := o.ambiguity.ResolveIn(s, e)
		switch p := resolved.(type) {
		case *ap.FunctionCall:
			_, domain := p.Callee.(*ap.DomainFunction)
			executable = !domain
		case *ap.ClosureCall:
			executable = true
		}
	case *ast.PReceive:
		executable = true
	}
	result:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not executable",exp)},!executable)
    return scopedAppendMessages(out,sourceAssignmentPropertyMessages(n,result).values())
}

func (o *scopedLocalTypingOwner) scopedOutlineStmtIn(n *ast.POutline) []sourcebase.Message {
    // allChildren completes before the original collect constructs any Message.
    children:=scopedFunctionSpecAllChildren(o.children.child,n)
    var invalid []sourceGhostMessagesVector
    for _,child:=range children {
        switch c:=child.(type) {
        case *ast.POld,*ast.PLabeledOld:
            invalid=append(invalid,sourceGhostError(c,"outline statements must not contain old expressions, use a before expression instead.",true))
        case *ast.PDeferStmt:
            invalid=append(invalid,sourceGhostError(c,"Currently, outline statements are not allowed to contain defer statements.",true))
        case *ast.PReturn:
            invalid=append(invalid,sourceGhostError(c,"outline statements must not contain return statements.",true))
        }
    }
    out:=sourceGhostError(n,"pure outline statements are not supported.",n.Spec.IsPure)
    out=sourceGhostMessageConcat(out,sourceGhostError(n,"outline statements cannot be marked as atomic.",n.Spec.IsAtomic))
    out=sourceGhostMessageConcat(out,sourceGhostError(n,"outline statements cannot be marked with 'opensInvariants'.",n.Spec.OpensInvs))
    out=sourceGhostMessageConcat(out,sourceGhostError(n,"Opaque outline statements are not supported.",n.Spec.IsOpaque))
    flat:=newSourceGhostMessagesBuilder()
    for _,messages:=range invalid {flat.addAll(messages)}
    return sourceGhostMessageConcat(out,flat.result()).values()
}
