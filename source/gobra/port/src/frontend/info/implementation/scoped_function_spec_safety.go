// Source: GhostMiscTyping.scala:153-178,214-239 and TerminationTyping.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// The outer spec attribute owns child validity. This local arm shares its
// scope with expression, entity, ghost context and termination checks.
func (o *scopedLocalTypingOwner) scopedFunctionSpecLocalIn(s *sourcebase.AttributeScope, n ast.PSpecification, parent scopedNodeRelation, rawEqual scopedBinaryTypes) ([]sourcebase.Message, bool) {
	spec, ok := n.(*ast.PFunctionSpec)
	if !ok {
		return nil, false
	}
    // Original case extractor binds all relevant constructor fields before
    // the first parent/typing demand.
    clauses:=spec.Clauses
    measures:=spec.TerminationMeasures
    isPure,isOpaque,opensInvs:=spec.IsPure,spec.IsOpaque,spec.OpensInvs
    var outputs []*ast.PNamedParameter
    parents:=parent.Apply(spec)
    if len(parents)==0{panic(scopedReceiverCollectionUnavailable{stage:"actual function-spec parent.head"})}
    if owner,ok:=parents[0].(ast.PCodeRootWithResult);ok{
        for _,p:=range owner.GetResult().Outs.Values(){
            switch x:=p.(type){
            case *ast.PNamedParameter:outputs=append(outputs,x)
            case *ast.PExplicitGhostParameter:
                if named,ok:=x.Actual.(*ast.PNamedParameter);ok{outputs=append(outputs,named)}
            }
        }
    }
    // Actual complete clauses.map(_.exp) before any assignable callback.
    exprs:=make([]ast.PExpression,0,clauses.Len())
    for _,c:=range clauses.Values(){
        switch x:=c.(type){
        case *ast.PRequires:exprs=append(exprs,x.Exp)
        case *ast.PPreserves:exprs=append(exprs,x.Exp)
        case *ast.PEnsures:exprs=append(exprs,x.Exp)
        default:util.Violation(fmt.Sprintf("unmatched function specification clause %T",c))
        }
    }
    clauseExprs:=ast.NewSourceMeasureTupleVectorFromMapped(exprs)
    out:=sourcebase.NoMessages()
    for _,expr:=range clauseExprs.Values(){out=scopedAppendMessages(out,o.AssignableToSpecIn(s,expr))}

    // Original n.pres is a separate strict collect after clause mapping.
    var pres []ast.PExpression
    for _,c:=range spec.Clauses.Values(){
        switch x:=c.(type){case *ast.PRequires:pres=append(pres,x.Exp);case *ast.PPreserves:pres=append(pres,x.Exp)}
    }
    preVector:=ast.NewSourceMeasureTupleVectorFromBuilderResult(pres)
    for _,pre:=range preVector.Values(){
        // Complete reflexive preorder before any illegalPreconditionNode.
        nodes:=append([]ast.PNode{pre},scopedFunctionSpecAllChildren(o.children.child,pre)...)
        for _,node:=range nodes{
            switch id:=node.(type){
            case *ast.POld,*ast.PLabeledOld,*ast.PBefore:
                out=scopedAppendMessages(out,scopedFunctionSpecIllegalOld(node,"preconditions"))
            case *ast.PIdnUse:
                if op,ok:=o.EntityIn(s,id).(*st.OutParameter);ok{
                    for _,p:=range outputs{
                        if p==op.Decl{
                            out=scopedAppendMessages(out,sourceGhostError(id,fmt.Sprintf("output parameter '%s' cannot be referenced in a precondition",id.Name),true).values())
                            break
                        }
                    }
                }
            }
        }
    }
    for _,m:=range measures.Values(){out=scopedAppendMessages(out,o.scopedSpecTerminationMeasureIn(s,m))}
    for _,m:=range measures.Values(){
        nodes:=scopedFunctionSpecAllChildren(o.children.child,m)
        for _,node:=range nodes{out=scopedAppendMessages(out,scopedFunctionSpecIllegalOld(node,"termination measures"))}
    }
    multipleNonConditional:=false
    if measures.Len()>1{
        for _,m:=range measures.Values(){if !scopedMeasureConditional(m){multipleNonConditional=true;break}}
    }
    out=scopedAppendMessages(out,sourceGhostError(spec,"Specifications can either contain one non-conditional termination measure or multiple conditional-termination measures.",multipleNonConditional).values())
    out=scopedAppendMessages(out,sourceGhostError(spec,"Termination measures must all have the same type.",!o.scopedFunctionSpecSameMeasureTypeIn(s,measures,rawEqual)).values())
    out=scopedAppendMessages(out,sourceGhostError(spec,"Opaque can only be used in combination with pure.",isOpaque&&!isPure).values())
    out=scopedAppendMessages(out,sourceGhostError(spec,"Annotation 'opensInvariants' can only be used in ghost members.",opensInvs&&!o.def.EnclosingGhostIn(s,o.mayInit.codeRoot.ApplyIn(s,spec))).values())
    return scopedAppendMessages(out,sourceGhostError(spec,"Annotation 'opensInvariants' can only be used in non-pure members.",opensInvs&&isPure).values()),true
}

func (o *scopedLocalTypingOwner) scopedFunctionSpecSameMeasureTypeIn(s *sourcebase.AttributeScope,measures ast.SourceFunctionSpecMeasuresVector, rawEqual scopedBinaryTypes)bool{
    // Strict collect of tuple measures completes before actual map(typ).
    var collected []*ast.PTupleTerminationMeasure
    for _,m:=range measures.Values(){if tuple,ok:=m.(*ast.PTupleTerminationMeasure);ok{collected=append(collected,tuple)}}
    tuples:=make([]st.ScopedSourceFrontendTypeVector,0,len(collected))
    for _,tuple:=range collected{
        tuples=append(tuples,st.ScopedSourceMapInvocationTypes(tuple.Tuple,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)}))
    }
    // Original forall only demands head in a nonempty callback; actual
    // retained Vector.equals includes its source reference shortcut.
    for _,types:=range tuples{
        equal,known:=types.ScopedSourceCaseVectorEquals(tuples[0],func(a,b st.Type)bool{return rawEqual(s,a,b)})
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual termination measure Type Vector equality"})}
        if !equal{return false}
    }
    return true
}
func scopedFunctionSpecAllChildren(child scopedNodeRelation,node ast.PNode)[]ast.PNode{
    var out []ast.PNode
    for _,n:=range child.Apply(node){
        sub:=scopedFunctionSpecAllChildren(child,n)
        out=append(out,n);out=append(out,sub...)
    }
    return out
}

func scopedVisitFunctionSpecNodes(child scopedNodeRelation, node ast.PNode, visit func(ast.PNode)) {
	visit(node)
	for _, n := range child.Apply(node) {
		scopedVisitFunctionSpecNodes(child, n, visit)
	}
}

func scopedFunctionSpecIllegalOld(node ast.PNode, context string) []sourcebase.Message {
	switch x := node.(type) {
	case *ast.PLabeledOld:
		if x.Label.Name == ast.PLabelNodeLhsLabel {
			return sourcebase.NoMessages()
		}
	case *ast.POld, *ast.PBefore:
	default:
		return sourcebase.NoMessages()
	}
	return sourceGhostError(node, "old expressions are not permitted in "+context, true).values()
}
