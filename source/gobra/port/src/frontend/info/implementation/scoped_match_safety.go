// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostExprTyping.scala:158-172 and TypeMerging.scala:58-79.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

func (t *scopedExprSafety) matchIn(s *sourcebase.AttributeScope,n *ast.PMatchExp) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    // Actual first strict clauses.map: type demand once for each
    // retained source occurrence, then allMergeableTypes.errors.
    types:=scopedSourceMatchClauseTypes(n.Clauses,func(e ast.PExpression)st.Type{
        return o.ExprTypeIn(s,e)
    })
    out:=sourceAssignmentPropertyMessages(n.Exp,o.identity.sourceAllMergeableResultIn(s,types)).values()
    // Original eager derived caseClauses Vector, not a second
    // filter of the full clause Vector or an early default count.
    for _,c:=range n.CaseClauses().Values() {
        if c==nil{panic(scopedMatchClauseUnavailable{})}
        pattern:=c.Pattern
        if _,adt:=pattern.(*ast.PMatchAdt);adt{
            l,r:=o.MiscTypeIn(s,pattern),o.ExprTypeIn(s,n.Exp)
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(c,o.assignability.SourceAssignableResultIn(s,l,r,mayInit)).values())
        }else{
            l,r:=o.MiscTypeIn(s,pattern),o.ExprTypeIn(s,n.Exp)
            // BaseProperty.failedProp label is by-name, demand only
            // for the failed actual comparison.
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(c,o.sourceComparableTypesResultIn(s,l,r)).values())
        }
    }
    pure:=sourceGhostError(n.Exp,"Expression has to be pure",!o.purity.checkIn(s,n.Exp,false)).values()
    var pureClauses []sourcebase.Message
    // Original second strict clauses.flatMap; demand each actual
    // expression again at this later source point.
    for _,cl:=range n.Clauses.Values() {
        e:=scopedSourceMatchClauseExpression(cl)
        pureClauses=scopedAppendMessages(pureClauses,sourceGhostError(e,"Expressions of cases have to be pure",!o.purity.checkIn(s,e,false)).values())
    }
    // The original creates moreThanOneDfltE before constructing
    // Cases cannot be empty, then concatenates in its distinct order.
    moreThanOneDflt:=sourceGhostError(n,"Match Expression can only have one default case",n.DefaultClauses().Len()>1).values()
    out=scopedAppendMessages(out,sourceGhostError(n.Clauses,"Cases cannot be empty",n.Clauses.Len()==0).values())
    out=scopedAppendMessages(out,pure)
    out=scopedAppendMessages(out,moreThanOneDflt)
    return scopedAppendMessages(out,pureClauses)
}

func scopedMergeAllIn(s *sourcebase.AttributeScope,xs []st.Type,merge func(*sourcebase.AttributeScope,st.Type,st.Type) (st.Type,bool)) (st.Type,bool) {
    if len(xs)==0 { return nil,false }
    t,known:=xs[0],true
    // Actual tail.foldLeft[Option[Type]]: None stays None while
    // the strict tail is still traversed, without further typeMerge.
    for _,v:=range xs[1:] {
        if known{t,known=merge(s,t,v)}
    }
    if !known{return nil,false}
    return t,true
}


// Actual clauses Vector map projection, used only immediately by
// typeMergeAll/property label. No publication or identity claim for
// arbitrary native type slices. Reject a non-source clause explicitly.
type scopedMatchClauseUnavailable struct{}
func(scopedMatchClauseUnavailable)Error()string{return "actual match expression source clause unavailable"}
func scopedSourceMatchClauseExpression(cl ast.PMatchExpClause)ast.PExpression{
    switch c:=cl.(type){
    case *ast.PMatchExpCase:if c!=nil{return c.Exp}
    case *ast.PMatchExpDefault:if c!=nil{return c.Exp}
    }
    panic(scopedMatchClauseUnavailable{})
}
func scopedSourceMatchClauseTypes(clauses ast.SourceMatchExpClausesVector,typ func(ast.PExpression)st.Type)[]st.Type{
    types:=make([]st.Type,0,clauses.Len())
    for _,cl:=range clauses.Values(){types=append(types,typ(scopedSourceMatchClauseExpression(cl)))}
    return types
}
