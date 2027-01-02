// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// StmtTyping.scala:199–307 and GhostTyping.scala:27–59.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/theory"
	"gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedCriticalSafety struct {
	o *scopedLocalTypingOwner
	ghost *scopedGhostLocationOwner
	stmtGhost *sourcebase.ScopedCachedAttribute[ast.PStatement, bool]
}

func newScopedCriticalSafety(o *scopedLocalTypingOwner, ghost *scopedGhostLocationOwner) scopedCriticalSafety {
	return scopedCriticalSafety{o:o, ghost:ghost, stmtGhost:newScopedStmtGhost(o, ghost)}
}

func newScopedStmtGhost(o *scopedLocalTypingOwner, ghost *scopedGhostLocationOwner) *sourcebase.ScopedCachedAttribute[ast.PStatement, bool] {
	var attr *sourcebase.ScopedCachedAttribute[ast.PStatement, bool]
	attr = &sourcebase.ScopedCachedAttribute[ast.PStatement, bool]{
		Name:"ghostStmtClassification", Node:nodeReceiver[ast.PStatement],
		Compute:func(s *sourcebase.AttributeScope, statement ast.PStatement) bool {
			switch n := statement.(type) {
			case ast.PGhostStatement:
				return true
			case *ast.PCritical:
				for _, child := range n.Stmts.Values() {
					if !attr.ApplyIn(s, child) {
						return false
					}
				}
				return true
			}
			if o.def.EnclosingGhostIn(s, statement) {
				return true
			}
			switch n := statement.(type) {
			case *ast.PAssignment:
				for _, left := range n.Left.Values() {
					if !ghost.ExprIn(s, left) {
						return false
					}
				}
				return true
			case *ast.PAssignmentWithOp:
				return ghost.ExprIn(s, n.Left)
			case *ast.PShortVarDecl:
				return scopedGhostVarDeclIn(s, ghost, n.Left.Values(), n.Right.Values())
			case *ast.PVarDecl:
				return scopedGhostVarDeclIn(s, ghost, n.Left.Values(), n.Right.Values())
			case *ast.PExpressionStmt:
				return ghost.ExprIn(s, n.Exp)
			default:
				return false
			}
		},
	}
	return attr
}

func scopedGhostVarDeclIn[L ast.PIdnNode](s *sourcebase.AttributeScope, ghost *scopedGhostLocationOwner, left []L, right []ast.PExpression) bool {
	switch property.StrictAssignMode(len(left),len(right)) {
	case property.Single:
		for i, l := range left {
			if !ghost.IdIn(s,l) && !ghost.ResultIn(s,right[i]) {
				return false
			}
		}
		return true
	case property.Multi:
		rightGhost := false
		for _, r := range right {
			if ghost.ResultIn(s,r) {
				rightGhost = true
				break
			}
		}
		for _, l := range left {
			if !rightGhost && !ghost.IdIn(s,l) {
				return false
			}
		}
		return true
	case property.Error:
		if len(right)==0 {
			for _, l := range left {
				if !ghost.IdIn(s,l) {
					return false
				}
			}
			return true
		}
	}
	util.Violation("expected single or multi assignment mode")
	return false
}

func (c scopedCriticalSafety) localIn(s *sourcebase.AttributeScope, node ast.PActualStatement) ([]sourcebase.Message, bool) {
	n, ok := node.(*ast.PCritical)
	if !ok {
		return nil, false
	}
	o := c.o
	validArgAtomicFuncCall := func(e ast.PExpression) bool {
		if c.ghost.ExprIn(s, e) {
			return true
		}
		switch e := e.(type) {
		case *ast.PIntLit, *ast.PFloatLit, *ast.PStringLit, *ast.PNilLit:
			return true
		case *ast.PNamedOperand:
			return o.addressability.ModifierIn(s, e) == theory.Exclusive
		case *ast.PDot:
			if o.addressability.ModifierIn(s, e) != theory.Exclusive {
				return false
			}
			switch e.Base.(type) {
			case ast.PType, *ast.PNamedOperand:
				return true
			}
		}
		return false
	}
	nonGhostAtomicFuncCall := func(i *ast.PInvoke) bool {
		p, _ := o.ambiguity.ResolveIn(s, i.Base)
		switch p := p.(type) {
		case *ap.Function:
			decl:=p.Symb.Decl
            isGhost, isAtomic := p.Symb.Ghost(), decl.Spec.IsAtomic
			argsAreFine := stmtAll(i.Args.Values(), validArgAtomicFuncCall)
			return !isGhost && isAtomic && argsAreFine
		case *ap.ReceivedMethod:
			spec := stmtMethodSpec(p.Symb)
			isGhost, isAtomic := p.Symb.Ghost(), spec.IsAtomic
			recvIsFine := validArgAtomicFuncCall(rt.As[ast.PExpression](rt.As[*ast.PDot](i.Base).Base))
			argsAreFine := stmtAll(i.Args.Values(), validArgAtomicFuncCall)
			return !isGhost && isAtomic && recvIsFine && argsAreFine
		default:
			return false
		}
	}
	isAtomicCall := func(e ast.PExpression) bool {
		call, ok := e.(*ast.PInvoke)
		return ok && nonGhostAtomicFuncCall(call)
	}
	var notGhostAtomicOp func(ast.PStatement) bool
	notGhostAtomicOp = func(stmt ast.PStatement) bool {
		switch stmt := stmt.(type) {
		case *ast.PExpressionStmt:
			return isAtomicCall(stmt.Exp)
		case *ast.PAssignment:
			leftOK := stmtAll(stmt.Left.Values(), func(a ast.PAssignee) bool {
				switch a := a.(type) {
				case *ast.PNamedOperand:
					return o.addressability.ModifierIn(s, a) == theory.Exclusive
				case *ast.PBlankIdentifier:
					return true
				default:
					return false
				}
			})
			if !leftOK||stmt.Right.Len()!=1{return false}
            if _,ok:=stmt.Right.At(0).(*ast.PInvoke);!ok{return false}
            return nonGhostAtomicFuncCall(rt.As[*ast.PInvoke](stmt.Right.At(0)))
		case *ast.PLabeledStmt:
			return notGhostAtomicOp(stmt.Stmt)
		case *ast.PShortVarDecl:
			leftOK := stmtAll(stmt.Left.Values(), func(id ast.PUnkLikeId) bool { return o.addressability.VariableIn(s, id) == theory.Exclusive })
			if !leftOK||stmt.Right.Len()!=1{return false}
            if _,ok:=stmt.Right.At(0).(*ast.PInvoke);!ok{return false}
            return nonGhostAtomicFuncCall(rt.As[*ast.PInvoke](stmt.Right.At(0)))
		case *ast.PCritical:
			for _, child := range stmt.Stmts.Values() {
				if notGhostAtomicOp(child) {
					return true
				}
			}
		}
		return false
	}

	m := o.mayInit.functionOrMethod.ApplyIn(s, n).Value
	var spec *ast.PFunctionSpec
	var inGhost bool
	switch m := m.(type) {
	case *ast.PFunctionDecl:
		inGhost, spec = o.def.EnclosingGhostIn(s, m), m.Spec
	case *ast.PMethodDecl:
		inGhost, spec = o.def.EnclosingGhostIn(s, m), m.Spec
	default:
		util.Violation("Unexpected case reached")
	}

	// Ghost statements and jumps are not part of the partition: jumps are rejected at
	// the point of the jump, not again by the critical region.
	var nonGhostStmts, atomicOps, invalid []ast.PStatement
	for _, stmt := range n.Stmts.Values() {
		if !c.stmtGhost.ApplyIn(s, stmt) && !stmtIsUnstructuredJump(stmt) {
			nonGhostStmts = append(nonGhostStmts, stmt)
		}
	}
	for _, s := range nonGhostStmts {
		if notGhostAtomicOp(s) {
			atomicOps = append(atomicOps, s)
		} else {
			invalid = append(invalid, s)
		}
	}

    exprT:=o.ExprTypeIn(s,n.Expr)
    subject:=n.Expr
    label:=fmt.Sprintf("Expression %v is of type %v but it should be of type pred()",n.Expr,exprT)
    actual:=o.underlying.UnderlyingTypeIn(s,exprT)
    expected:=st.ScopedSourceEmptyPredT()
    invalidPred:=true
    if pred,ok:=actual.(*st.PredT);ok{
        av,ak:=pred.ScopedSourcePredVector()
        ev,ek:=expected.ScopedSourcePredVector()
        if !ak||!ek{panic(scopedReceiverCollectionUnavailable{stage:"actual critical PredT source equality"})}
        as,ak:=av.ScopedSourceSize();es,ek:=ev.ScopedSourceSize()
        if !ak||!ek{panic(scopedReceiverCollectionUnavailable{stage:"actual critical PredT source size"})}
        invalidPred=as!=es
    }
    out:=sourceGhostError(subject,label,invalidPred)
    invalidMessages:=newSourceGhostMessagesBuilder()
    for _,stmt:=range invalid{
        invalidMessages.addAll(sourceGhostError(stmt,fmt.Sprintf("Statement %v is not allowed in a critical region. The only non-ghost statements allowed in a critical region are calls to atomic operations.",stmt),true))
    }
    out=sourceGhostMessageConcat(out,invalidMessages.result())
    extraAtomic:=newSourceGhostMessagesBuilder()
    for i:=1;i<len(atomicOps);i++{
        extraAtomic.addAll(sourceGhostError(atomicOps[i],"At most one atomic operation is allowed in a critical region.",true))
    }
    out=sourceGhostMessageConcat(out,extraAtomic.result())
    return sourceGhostMessageConcat(out,sourceGhostError(n,"Only ghost members marked with 'opensInvariants' may open invariants.",inGhost&&!spec.OpensInvs)).values(),true
}
