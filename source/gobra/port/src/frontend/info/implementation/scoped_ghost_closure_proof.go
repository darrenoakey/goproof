// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostAssignability.scala:242–271, separate from ordinary proof validity.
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

func (g scopedGhostRemaining) ghostClosureProofIn(s *sourcebase.AttributeScope, proof *ast.PClosureImplProof,
	proofCall sourcebase.ScopedEval[*ast.PClosureImplProof, *ast.PInvoke],
) []sourcebase.Message {
	target := g.ghostProofSpecTargetIn(s, proof.Impl.Spec)
	specArgs, specResult := g.closureSpecGhostSignatureIn(s, proof.Impl.Spec)
	if target.SpecifiesGhostClosures() {
		return sourceGhostError(proof.Impl.Closure,
			fmt.Sprintf("only ghost or pure closures can implement the ghost closure spec %v, but %v is neither",
				proof.Impl.Spec, proof.Impl.Closure),
			!target.IsPure() && !g.locations.ExprIn(s, proof.Impl.Closure)).values()
	}
	callNode := proofCall(s, proof)
	if g.locations.ExprIn(s, callNode.Base.(ast.PExpression)) {
		return sourceGhostEmptyMessages().values()
	}
	resolved, _ := g.locations.o.ambiguity.ResolveIn(s, callNode)
	switch call := resolved.(type) {
	case *ap.FunctionCall:
        // Kiama error's label is strict (String, not => String). Keep
        // the actual diagnostic demand before computing the RHS pair.
        label:=fmt.Sprintf("the ghostness of arguments and results of %v and %v does not match",proof.Impl.Spec,callNode.Base)
		callArgs := g.locations.CalleeArgsIn(s, call)
		callResult := g.locations.CalleeReturnIn(s, call)
		return sourceGhostError(callNode,label,
			!scopedGhostProofSignatureEqual(specArgs, specResult, callArgs, callResult)).values()
	case *ap.ClosureCall:
        // Original interpolation has c.spec (Option), not spec.get.
        // Preserve the existing supported AST diagnostic projection,
        // including the actual empty Option without an artificial Get.
        specLabel:=fmt.Sprint(proof.Impl.Spec)
        opt:=callNode.Spec
        rhsLabel:="None"
        if !opt.IsEmpty(){
            value:=opt.Get()
            if value==nil{rhsLabel="Some(null)"}else{rhsLabel=fmt.Sprintf("Some(%v)",value)}
        }
        label:="the ghostness of arguments and results of "+specLabel+" and "+rhsLabel+" does not match"
		callArgs, callResult := g.closureSpecGhostSignatureIn(s, call.Spec)
		return sourceGhostError(callNode,label,
			!scopedGhostProofSignatureEqual(specArgs, specResult, callArgs, callResult)).values()
	default:
		util.Violation("expected function call")
		return nil
	}
}

func (g scopedGhostRemaining) ghostProofSpecTargetIn(s *sourcebase.AttributeScope, spec *ast.PClosureSpecInstance) st.ClosureSpecTarget {
	p, _ := g.locations.o.ambiguity.ResolveIn(s, spec.Func)
	target, ok := p.(ap.ClosureSpecTarget)
	if !ok {
		util.Violation(fmt.Sprintf("expected a closure spec or function literal, but got %v", spec.Func))
	}
	return target.GetSymb().(st.ClosureSpecTarget)
}

func scopedGhostProofSignatureEqual(aArgs, aResult, bArgs, bResult gs.GhostType) bool {
	// The pinned GhostType has one concrete case class. Compare the two
	// complete tuple values, not merely their aggregate IsGhost flags.
	return gs.ScopedSourceGhostEqual(aArgs,bArgs) &&
        gs.ScopedSourceGhostEqual(aResult,bResult)
}
