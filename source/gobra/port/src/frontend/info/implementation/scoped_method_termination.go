// Source: typing/TerminationTyping.scala:19-42 and typing/ghost/GhostMemberTyping.scala:90-149,177-203
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedMethodTermination struct {
	child scopedNodeRelation
	pure *scopedPurity
}

func scopedMeasureConditional(n ast.PTerminationMeasure) bool {
	switch x:=n.(type) {
	case *ast.PTupleTerminationMeasure: return x.Cond.IsDefined()
	case *ast.PWildcardMeasure: return x.Cond.IsDefined()
	default: util.Violation("unmatched termination measure "+n.String()); return false
	}
}

func scopedGuaranteedTermination(n ast.PNode,measures ast.SourceFunctionSpecMeasuresVector,reason string) []sourcebase.Message {
	out:=sourceGhostError(n,reason+", but no termination measure was found.",measures.Len()==0).values()
	for _,m:=range measures.Values() {
		out=append(out,sourceGhostError(m,reason+", but Gobra does currently not support conditional termination measures to establish termination.",scopedMeasureConditional(m)).values()...)
	}
	return out
}

func (t *scopedMethodTermination) GhostIn(_ *sourcebase.AttributeScope,n *ast.PMethodSig) []sourcebase.Message {
	return scopedGuaranteedTermination(n,n.Spec.TerminationMeasures,"Ghost interface methods must terminate")
}

func (t *scopedMethodTermination) PureIn(s *sourcebase.AttributeScope,n *ast.PMethodSig) []sourcebase.Message {
	return t.PureMemberIn(s,n,n.Spec,n.Result,n.Args)
}
func (t *scopedMethodTermination) PureMemberIn(s *sourcebase.AttributeScope,n ast.PNode,spec *ast.PFunctionSpec,result *ast.PResult,args ast.SourceParameterVector) []sourcebase.Message {
	if !spec.IsPure { util.Violation("wellDefPureSpec may only be called for a pure member.") }
    out:=sourceGhostError(n,"For now, pure methods and pure functions must have exactly one result argument",result.Outs.Len()!=1).values()
    posts:=spec.ScopedSourcePosts()
    for _,post:=range posts.Values(){
        out=append(out,t.pure.StrongIn(s,post)...)
        // Original allChildren produces its whole strict preorder Vector
        // before illegalOldNode callbacks on post +: allChildren(post).
        var nodes []ast.PNode
        var collect func(ast.PNode)
        collect=func(n ast.PNode){
            nodes=append(nodes,n)
            for _,child:=range t.child.Apply(n){collect(child)}
        }
        collect(post)
        for _,node:=range nodes{
            switch x:=node.(type){
            case *ast.PLabeledOld:
                if x.Label.Name!=ast.PLabelNodeLhsLabel{out=append(out,sourceGhostError(node,"old expressions are not permitted in postconditions of pure members",true).values()...)}
            case *ast.POld,*ast.PBefore:out=append(out,sourceGhostError(node,"old expressions are not permitted in postconditions of pure members",true).values()...)
            }
        }
    }
    // pureMembersCannotHavePreserves has its own actual assert and
    // complete clause collect before the error flatMap.
    rt.Assert(spec.IsPure,nil)
    var preserves []ast.PExpression
    for _,c:=range spec.Clauses.Values(){if p,ok:=c.(*ast.PPreserves);ok{preserves=append(preserves,p.Exp)}}
    selected:=ast.NewSourceMeasureTupleVectorFromBuilderResult(preserves)
    for _,p:=range selected.Values(){
        out=append(out,sourceGhostError(p,"Pure functions and pure methods cannot have preserves clauses.Considering replacing this preserves clause with a precondition.",true).values()...)
    }
    out=append(out,scopedSourceNonVariadicArguments(args)...)
    return append(out,scopedGuaranteedTermination(n,spec.TerminationMeasures,"Pure members must terminate")...)
}
