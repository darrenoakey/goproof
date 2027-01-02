// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostExprTyping.scala:55-72,134-144,271-400,850-855.
package implementation

import (
    "fmt"
    "math/big"

    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    "gobra-direct/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
)

func (t *scopedExprSafety) quantifierIn(s *sourcebase.AttributeScope,n,body ast.PExpression,triggers ast.SourceTriggerListVector,exists bool) []sourcebase.Message {
    o:=t.owner
    mayInit:=false
    if exists { mayInit=o.mayInit.MayInitIn(s,n) }
    // Pinned validTriggers intentionally returns no diagnostics. Trigger node
    // traversal is done by the shared outer safety guard; do not skip it.
    out:=o.AssignableToSpecIn(s,body)
    if exists {
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(n,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,body),st.BooleanT,mayInit)).values())
    }
    require,_:=t.config.RequireTriggers()
    out=scopedAppendMessages(out,sourceGhostError(n,"found a quantifier without triggers.",require&&triggers.Len()==0).values())
    if !t.containsRelational(body) { return out }
    for _,e:=range t.perExecutionPartsIn(s,body).Values() {
        out=scopedAppendMessages(out,sourceGhostError(e,
            fmt.Sprintf("in a quantifier over a relational assertion, every expression outside of low and rel must have one value for all executions, but %v may differ between executions; use rel(e, i) to refer to its value in execution i",e),true).values())
    }
    return out
}

func (t *scopedExprSafety) relIn(s *sourcebase.AttributeScope,n *ast.PRel) []sourcebase.Message {
    out:=t.owner.typeSafety.isExpr.OutIn(s,n.Exp)
    label:=fmt.Sprintf("rel expressions are currently only supported if the '%s' and the '%s' flags are used.",frontend.HyperModeOptionName,frontend.EnableExperimentalHyperFeaturesOptionName)
    hyper,_:=t.config.HyperMode()
    unsupported:=!hyper
    if !unsupported{
        experimental,_:=t.config.EnableExperimentalHyperFeatures()
        unsupported=!experimental
    }
    out=scopedAppendMessages(out,sourceGhostError(n,label,unsupported).values())
    lit:=n.Lit.Lit
    litLabel:=fmt.Sprintf("executions are numbered from 0 to 1, but %v was provided. ",lit)
    out=scopedAppendMessages(out,sourceGhostError(n,litLabel,lit.Sign()<0||lit.Cmp(big.NewInt(2))>=0).values())
    return scopedAppendMessages(out,t.relationalPositionIn(s,n))
}

func (t *scopedExprSafety) relationalPositionIn(s *sourcebase.AttributeScope,n ast.PNode) []sourcebase.Message {
    err:=t.relationalPositionErrorIn(s,n)
    // Original map(error) and getOrElse(noMessages) separately.
    var mapped ast.SourceAstOption[[]sourcebase.Message]
    if err.IsEmpty(){mapped=ast.NewSourceAstNone[[]sourcebase.Message]()}else{mapped=ast.NewSourceAstSome(sourceGhostError(n,err.Get(),true).values())}
    if mapped.IsEmpty(){return sourceGhostEmptyMessages().values()}
    return mapped.Get()
}
func(t *scopedExprSafety)relationalPositionErrorIn(s *sourcebase.AttributeScope,n ast.PNode)ast.SourceAstOption[string]{
    const condition="relational expressions (low, lowContext, rel) are only supported in assertions and in conditions of ghost if-statements, but not in conditions of non-ghost statements"
    const value="relational expressions (low, lowContext, rel) cannot be used as values of (ghost) variables or results yet, due to a bug in Viper's SIF plugin (https://github.com/viperproject/silver/issues/950)"
    const pureBody="relational expressions (low, lowContext, rel) cannot occur in the body of a pure function or method"
    const pureContract="relational expressions (low, lowContext, rel) are not yet supported in the contracts of pure functions and methods"
    fail:=func(msg string)ast.SourceAstOption[string]{return ast.NewSourceAstSome(msg)}
    no:=ast.NewSourceAstNone[string]()
    equal:=func(a,b ast.PNode)bool{
        same,known:=ast.ScopedAstExactProductEqual(a,b)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual relational position source AST equality"})}
        return same
    }
    for child:=n;; {
        parents:=t.parent.Apply(child)
        if len(parents)==0 { return no }
        parent:=parents[0]
        switch p:=parent.(type) {
        case *ast.PLow,*ast.PRel:
            return fail("relational expressions (low, lowContext, rel) cannot be nested inside 'low' or 'rel'")
        case *ast.PInvoke:
            for _,arg:=range p.Args.Values() {
                if equal(arg,child) { return fail("relational expressions cannot be passed as arguments to functions, methods, or predicates") }
            }
        case *ast.PFunctionSpec:
            if pps:=t.parent.Apply(p); len(pps)>0 {
                switch member:=pps[0].(type) {
                case *ast.PFunctionDecl: if member.Spec.IsPure { return fail(pureContract) }
                case *ast.PMethodDecl: if member.Spec.IsPure { return fail(pureContract) }
                case *ast.PMethodSig: if member.Spec.IsPure { return fail(pureContract) }
                }
            }
            return no
        case *ast.PReturn:
            enc:=t.functionOrMethod.ApplyIn(s,p)
            if enc.Defined {
                switch member:=enc.Value.(type) {
                case *ast.PFunctionDecl: if member.Spec.IsPure { return fail(pureBody) }
                case *ast.PMethodDecl: if member.Spec.IsPure { return fail(pureBody) }
                }
            }
            return fail(value)
        case *ast.PLoopSpec:
            return no
        case *ast.PIfClause:
            if equal(p.Condition,child) && t.owner.def.EnclosingGhostIn(s,p) { return no }
            return fail(condition)
        case *ast.PAssignment,*ast.PAssignmentWithOp,*ast.PShortVarDecl,*ast.PVarDecl:
            return fail(value)
        case *ast.PForStmt,*ast.PExpressionStmt,*ast.PSendStmt:
            return fail(condition)
        case ast.PStatement,ast.PMember:
            return no
        }
        // In particular a non-argument child of an invoke must advance to
        // its parent too; the guarded Scala invoke case would not match.
        child=parent
    }
}

func (t *scopedExprSafety) containsRelational(n ast.PNode) bool {
    var all []ast.PNode
    var visit func(ast.PNode)
    visit=func(x ast.PNode) {
        for _,c:=range t.owner.children.child.Apply(x) { all=append(all,c); visit(c) }
    }
    visit(n)
    for _,c:=range append([]ast.PNode{n},all...) {
        switch c.(type) { case *ast.PLow,*ast.PLowContext,*ast.PRel: return true }
    }
    return false
}

func (t *scopedExprSafety) isReferenceTypeIn(s *sourcebase.AttributeScope,ty st.Type) bool {
    switch t.owner.underlying.UnderlyingTypeIn(s,ty).(type) {
    case st.PointerT,*st.SliceT,*st.MapT,*st.ChannelT,*st.InterfaceT,*st.FunctionT:
        return true
    default:
        return false
    }
}

func (t *scopedExprSafety) perExecutionPartsIn(s *sourcebase.AttributeScope,e ast.PExpression)ast.SourceMeasureTupleVector{
    o:=t.owner
    empty:=func()ast.SourceMeasureTupleVector{return ast.NewSourceMeasureTupleVectorFromBuilderResult(nil)}
    single:=func(e ast.PExpression)ast.SourceMeasureTupleVector{return ast.NewSourceMeasureTupleVectorFromBuilderResult([]ast.PExpression{e})}
    sub:=func(n ast.PNode)ast.SourceMeasureTupleVector{
        var out []ast.PExpression
        for _,c:=range o.children.child.Apply(n){
            if child,ok:=c.(ast.PExpression);ok{out=append(out,t.perExecutionPartsIn(s,child).Values()...)}
        }
        return ast.NewSourceMeasureTupleVectorFromBuilderResult(out)
    }
    switch n:=e.(type){
    case *ast.PLow,*ast.PLowContext,*ast.PRel:return empty()
    case *ast.PForall:if t.containsRelational(n.Body){return empty()};return t.perExecutionPartsIn(s,n.Body)
    case *ast.PExists:if t.containsRelational(n.Body){return empty()};return t.perExecutionPartsIn(s,n.Body)
    case *ast.PNamedOperand:
        switch o.EntityIn(s,n.Id).(type){
        case *st.BoundVariable:return empty()
        case st.Variable:return single(n)
        default:return empty()
        }
    case *ast.PAccess,*ast.PPredicateAccess,*ast.PDeref:return single(e)
    case *ast.PDot:
        p,_:=o.ambiguity.ResolveIn(s,n)
        if f,ok:=p.(*ap.FieldSelection);ok{
            base,path:=f.Base,f.Path
            if t.isReferenceTypeIn(s,o.ExprTypeIn(s,base)){return single(e)}
            for _,step:=range path{if _,deref:=step.(*resolution.Deref);deref{return single(e)}}
            return t.perExecutionPartsIn(s,base)
        }
        return sub(n)
    case *ast.PIndexedExp:
        switch o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,n.Base)).(type){case *st.SliceT,*st.MapT:return single(e);default:return sub(n)}
    case *ast.PInvoke:
        p,_:=o.ambiguity.ResolveIn(s,n)
        if f,ok:=p.(*ap.FunctionCall);ok{
            switch f.Callee.(type){case *ap.DomainFunction,ap.BuiltInFunctionKind:return sub(n)}
        }
        if _,call:=p.(ap.FunctionLikeCall);call{return single(e)}
        return sub(n)
    case *ast.PUnfolding:return t.perExecutionPartsIn(s,n.Op)
    case *ast.PLet:
        // Original actual shorter strict zip before collect's recursive
        // guards, then complete names.toSet; only then compute body parts.
        type pair struct{id ast.PUnkLikeId;bound ast.PExpression}
        // Capture exact zipped source occurrences. The concrete id carrier
        // is PUnkLikeId; no lookup or synthetic expression is involved.
        zipped:=make([]*pair,min(n.Ass.Left.Len(),n.Ass.Right.Len()))
        for i:=range zipped{zipped[i]=&pair{n.Ass.Left.At(i),n.Ass.Right.At(i)}}
        var names []string
        for _,p:=range zipped{
            if t.perExecutionPartsIn(s,p.bound).Len()==0{names=append(names,p.id.GetName())}
        }
        nameVector:=ast.NewSourceBackendAnnotationValuesVectorFromBuilderResult(names)
        oneValue:=sourceClosureSpecKeysSet(nameVector)
        parts:=t.perExecutionPartsIn(s,n.Op)
        return parts.ScopedSourceFilter(func(op ast.PExpression)bool{
            if named,ok:=op.(*ast.PNamedOperand);ok{return !sourceClosureSpecKeyContains(oneValue,named.Id.Name)}
            return true
        })
    default:return sub(e)
    }
}
