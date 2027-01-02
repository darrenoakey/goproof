// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostWellDef.scala statement and expression local rules.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedGhostRemaining struct {
	locations *scopedGhostLocationOwner
	local scopedGhostLocalRules
	assign scopedGhostAssignments
	returns *scopedReturnStatement
}

// Only the closure-proof statement remains an unowned case in this cluster.
// Do not turn its false into an empty, successful diagnostic collection.
func (g scopedGhostRemaining) stmtLocalIn(s *sourcebase.AttributeScope, n ast.PStatement) ([]sourcebase.Message, bool) {
	switch x := n.(type) {
	case *ast.PClosureImplProof:
		return nil, false
	case *ast.PAssignment:
		return g.assign.sourceAssigneeIn(s,x.Right,x.Left).values(),true
	case *ast.PAssignmentWithOp:
		return g.assign.sourceSingleAssigneeIn(s,x.Right,x.Left).values(),true
	case ast.PGhostStatement:
		return sourcebase.NoMessages(), true
	}
	if g.local.enclosing(s, n) {
		return sourcebase.NoMessages(), true
	}
	switch x := n.(type) {
	case *ast.PForStmt:
        ghostChildFound:=g.sourceGhostLoopChildFound(s,x)
        return sourceGhostError(n,"ghost error: Found ghost child expression but expected none",ghostChildFound).values(),true
	case ast.PMember:
		return g.local.memberIn(s, x), true
	case *ast.PLabeledStmt, *ast.PEmptyStmt, *ast.PBlock, *ast.PSeq, *ast.PExpressionStmt,
		*ast.POutline, *ast.PCritical, *ast.PShortForRange, *ast.PAssForRange:
		return sourcebase.NoMessages(), true
	case *ast.PSendStmt, *ast.PIfStmt, *ast.PExprSwitchStmt, *ast.PTypeSwitchStmt,
		*ast.PGoStmt, *ast.PSelectStmt, *ast.PBreak, *ast.PContinue, *ast.PGoto, *ast.PDeferStmt:
		return sourceGhostError(n, "ghost error: Found ghost child expression but expected none", !g.local.nonGhost(s, n)).values(), true
	case *ast.PShortVarDecl:
		return g.assign.sourceIdIn(s,x.Right,x.Left).values(),true
	case *ast.PReturn:
		right:=x.Exps
        if right.Len()!=0&&!g.returns.proof.ApplyIn(s,x).Defined {
            params:=g.returns.sourceReturnParamsForGhostIn(s,x)
            return g.assign.sourceParamIn(s,right,params).values(),true
		}
		return sourcebase.NoMessages(), true
	default:
		panic(fmt.Sprintf("unexpected statement in ghost separation: %T", n))
	}
}

// Exact expression separation branches, including resolved closure calls.
func (g scopedGhostRemaining) exprLocalIn(s *sourcebase.AttributeScope, n ast.PExpression) ([]sourcebase.Message, bool) {
	o := g.locations.o
	switch x := n.(type) {
	case ast.PGhostExpression, *ast.PDot, *ast.PDeref, *ast.PIndexedExp, *ast.PSliceExp,
		*ast.PTypeAssertion, *ast.PNamedOperand, *ast.PNegation, *ast.PBitNegation, ast.PBinaryExp,
		*ast.PUnfolding, *ast.PAsserting, *ast.PLength, *ast.PCapacity, ast.PLiteral,
		*ast.PReference, *ast.PBlankIdentifier, *ast.PIota, *ast.PPredConstructor, *ast.PUnpackSlice:
		return sourcebase.NoMessages(), true
	case *ast.PCompositeLitOrPredConstructor:
		util.Violation(fmt.Sprintf("unresolved literal/predicate-constructor ambiguity: %v",x))
        return nil,false
	case *ast.PReceive:
		return sourceGhostError(x, "ghost error: Found ghost child expression, but expected none",
			!g.local.enclosing(s, x) && !g.local.nonGhost(s, x)).values(), true
	case *ast.PInvoke:
		expr, typ := o.ambiguity.ExprOrTypeIn(s, x.Base)
		resolved, _ := o.ambiguity.ResolveIn(s, x)
		if _, ok := resolved.(*ap.Conversion); typ != nil && ok {
			return sourcebase.NoMessages(), true
		}
		if expr != nil {
			switch call := resolved.(type) {
			case *ap.FunctionCall:
				out := sourceGhostError(x, "ghost error: Found call to non-ghost impure function in ghost code",
					g.local.enclosing(s, x) &&
						!g.locations.CalleeGhostIn(s,call).IsGhost() &&
						len(o.IsPureExprIn(s, x)) != 0)
				args := g.locations.CalleeArgsIn(s, call)
				return sourceGhostMessageConcat(out,g.locations.SourceArgsAssignableIn(s,call,gs.ScopedSourceGhostTuple(args))).values(),true
			case *ap.ClosureCall:
				return g.closureCallIn(s, x, call), true
			case *ap.PredicateCall, *ap.PredExprInstance:
				return sourcebase.NoMessages(), true
			}
		}
		util.Violation("expected conversion, function call, or predicate call")
        return nil,false
	case *ast.PNew:
		if g.local.enclosing(s, x) {
			_, ok := o.ExprTypeIn(s, x).(*st.GhostPointerT)
			util.ViolationCondition(ok, func() string { return "Cannot allocate non-ghost memory in ghost code." })
		} else {
			_, ok := o.ExprTypeIn(s, x).(*st.ActualPointerT)
			util.ViolationCondition(ok, func() string { return "Cannot allocate ghost memory in non-ghost code." })
		}
		return sourcebase.NoMessages(), true
    case *ast.PMake:
        if g.local.enclosing(s,x){
            if _,ghostSlice:=x.Typ.(*ast.PGhostSliceType);ghostSlice{return sourceGhostEmptyMessages().values(),true}
            return sourceGhostError(x,"Allocating memory with make within ghost code is forbidden",true).values(),true
        }
        args:=x.Args
        found:=false
        for _,arg:=range args.Values(){
            if !g.local.nonGhost(s,arg){found=true;break}
        }
        return sourceGhostError(x,"ghost error: make expressions may not contain ghost expressions",found).values(),true
	default:
		panic(fmt.Sprintf("unexpected expression in ghost separation: %T", n))
	}
}

// GhostWellDef.scala and GhostAssignability.scala closure-call rules. The
// target's identity and signature come from the same resolved declaring entity.
func (g scopedGhostRemaining) closureCallIn(s *sourcebase.AttributeScope, n *ast.PInvoke, call *ap.ClosureCall) []sourcebase.Message {
	p, _ := g.locations.o.ambiguity.ResolveIn(s, call.Spec.Func)
	pattern, ok := p.(ap.ClosureSpecTarget)
	if !ok {
		util.Violation(fmt.Sprintf("expected a closure spec or function literal, but got %v", call.Spec.Func))
	}
	target := pattern.GetSymb().(st.ClosureSpecTarget)
	out := sourceGhostError(n, fmt.Sprintf("ghost error: Found call to a closure with spec %v, which specifies neither ghost nor pure closures, in ghost code or with a ghost closure", call.Spec),
		(g.local.enclosing(s, n) || g.locations.ExprIn(s, call.Callee)) &&
			!target.SpecifiesGhostClosures() && !target.IsPure())
    // GhostWellDef diagnostic above and actual ghostAssignableToClosureCall
    // each resolve its own original target. Keep the separate source guard.
    assignTarget:=g.ghostProofSpecTargetIn(s,call.Spec)
    if assignTarget.IsPure() || assignTarget.SpecifiesGhostClosures() || g.locations.ExprIn(s,call.Callee){
        return sourceGhostMessageConcat(out,sourceGhostEmptyMessages()).values()
    }
    // Original call.maybeSpec.get is a separate Some(spec) demand, followed
    // by the signature def's own target-resolution demand.
    argGhosts,_:=g.closureSpecGhostSignatureIn(s,call.MaybeSpec().Get())
    flags:=gs.ScopedSourceGhostTuple(argGhosts)
    args,known:=call.ScopedSourceArgs()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ClosureCall argument Vector"})}
    type pair struct{arg ast.PExpression;flag bool}
    pairs:=make([]pair,min(args.Len(),flags.Len()))
    for i:=range pairs{pairs[i]=pair{args.At(i),flags.At(i)}}
    // Original strict zip before flatMap; actual expression, not result,
    // ghost classification is demanded once in each source callback.
    builder:=newSourceGhostMessagesBuilder()
    for _,p:=range pairs{
        builder.addAll(sourceGhostError(p.arg,"ghost error: ghost cannot be assigned to non-ghost",g.locations.ExprIn(s,p.arg)&&!p.flag))
    }
    return sourceGhostMessageConcat(out,builder.result()).values()
}

func (g scopedGhostRemaining) closureSpecGhostSignatureIn(s *sourcebase.AttributeScope, spec *ast.PClosureSpecInstance) (gs.GhostType, gs.GhostType) {
    target:=g.ghostProofSpecTargetIn(s,spec)
    args,results,context:=sourceClosureSpecTargetArgs(target),target.Result().Outs,target.Context()
    typing:=func(params ast.SourceParameterVector)gs.GhostType{
        return gs.ScopedSourceGhostMapParameters(params,func(p ast.PParameter)bool{
            return target.SpecifiesGhostClosures() || g.locations.paramInContext(s,context,p)
        })
    }
    noKeys:=true
    for i:=0;i<spec.Params.Len();i++{
        if !spec.Params.At(i).Key.IsEmpty(){noKeys=false;break}
    }
    var remaining ast.SourceParameterVector
    if noKeys{
        remaining=args.ScopedSourceDrop(spec.Params.Len())
    }else{
        bound:=sourceClosureSpecKeysSet(spec.ParamKeys())
        remaining=args.Filter(func(p ast.PParameter)bool{
            switch actual:=p.(type){
            case *ast.PNamedParameter:
                if sourceClosureSpecKeyContains(bound,actual.Id.Name){return false}
            case *ast.PExplicitGhostParameter:
                if named,ok:=actual.Actual.(*ast.PNamedParameter);ok{
                    if sourceClosureSpecKeyContains(bound,named.Id.Name){return false}
                }
            }
            return true
        })
    }
    argTypes:=typing(remaining)
    resultTypes:=typing(results)
	return argTypes, resultTypes
}
