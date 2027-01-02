// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:476-482,584-589,616-710.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

func (t *scopedExprSafety) makeIn(s *sourcebase.AttributeScope,n *ast.PMake) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    var out []sourcebase.Message
    for _,arg:=range n.Args.Values() {
        out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(arg,o.assignability.SourceAssignableResultIn(s,o.ExprTypeIn(s,arg),o.expressions.intType,mayInit)).values())
        v:=o.constants.intConstantEvaluationSourceIn(s,arg)
        out=scopedAppendMessages(out,sourceGhostError(arg,"arguments to make must be non-negative",!v.IsEmpty()&&v.Get().Sign()<0).values())
    }
    u:=o.underlying.UnderlyingSourcePIn(s,n.Typ)
    if u.IsEmpty(){util.Violation(fmt.Sprintf("unexpected case reached: underlyingTypeP(%v) returned None",n.Typ))}
    switch ty:=u.Get().(type) {
    case *ast.PSliceType,*ast.PGhostSliceType:
        out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("too many arguments to make(%v)",n.Typ),n.Args.Len()>2).values())
        out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("missing len argument to make(%v)",n.Typ),n.Args.Len()==0).values())
        if n.Args.Len()==2 {
            l:=o.constants.intConstantEvaluationSourceIn(s,n.Args.At(0))
            c:=o.constants.intConstantEvaluationSourceIn(s,n.Args.At(1))
            out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("len larger than cap in make(%v)",n.Typ),!l.IsEmpty()&&!c.IsEmpty()&&l.Get().Cmp(c.Get())>0).values())
        }
    case *ast.PChannelType:
        out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("too many arguments passed to make(%v)",n.Typ),n.Args.Len()>1).values())
    case *ast.PMapType:
        key:=ty.Key
        out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("too many arguments passed to make(%v)",n.Typ),n.Args.Len()>1).values())
        out=scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("key type %v is not comparable",key),!o.complexTypes.comparableIn(s,o.SymbTypeIn(s,key))).values())
    default:
        out=scopedAppendMessages(out,sourceGhostError(n.Typ,fmt.Sprintf("cannot make type %v",n.Typ),true).values())
    }
    return out
}

func (t *scopedExprSafety) blankIn(n *ast.PBlankIdentifier) []sourcebase.Message {
    parents:=t.parent.Apply(n)
    if len(parents)!=1 { util.Violation("blank identifier always has a parent") }
    switch p:=parents[0].(type) {
    case *ast.PAssignment,*ast.PAssForRange,*ast.PSelectAssRecv:
        return sourcebase.NoMessages()
    default:
        return sourceGhostError(n,fmt.Sprintf("blank identifier is not allowed in %v",p),true).values()
    }
}

func (t *scopedExprSafety) predConstructorIn(s *sourcebase.AttributeScope,n *ast.PPredConstructor) []sourcebase.Message {
    o:=t.owner
    // Original mayInit precedes wellDefMisc(base).out, then miscType.
    mayInit:=o.mayInit.MayInitIn(s,n)
    out:=o.miscSafety.wellDef.OutIn(s,n.Id)
    typ:=o.MiscTypeIn(s,n.Id)
    sourceApplication:=func(given ast.SourceInvokeArgsVector,expected st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
        if given.Len()==0{
            n,known:=expected.ScopedSourceSize()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor expected Vector"})}
            if n==0{return sourcebase.NoMessages()}
        }
        args:=st.ScopedSourceMapInvocationTypes(given,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
        result:=o.assignability.SourceMultiResultIn(s,args,expected,mayInit)
        msgs:=sourceAssignmentPropertyMessages(n,result).values()
        // Original p.args.flatMap(x => x.map(isExpr(_).out).getOrElse(noMessages)).
        // Re-demand original Options in order, not the earlier given vector.
        for i:=0;i<n.Args.Len();i++{
            option:=n.Args.At(i)
            var mapped ast.SourceAstOption[[]sourcebase.Message]
            if option.IsEmpty(){mapped=ast.NewSourceAstNone[[]sourcebase.Message]()}else{
                mapped=ast.NewSourceAstSome(o.typeSafety.isExpr.OutIn(s,option.Get()))
            }
            child:=sourcebase.NoMessages()
            if !mapped.IsEmpty(){child=mapped.Get()}
            msgs=scopedAppendMessages(msgs,child)
        }
        return msgs
    }
    switch f:=typ.(type) {
    case *st.FunctionT:
        marked:=f.ScopedSourceFunctionVectorMarked()
        var args st.ScopedSourceFrontendTypeVector
        if marked{
            var known bool
            args,known=f.ScopedSourceFunctionVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor FunctionT args"})}
        }
        if f.Result()==st.AssertionT {
            if marked{
                prepared:=st.ScopedSourcePredConstructorArgs(n.Args)
                given:=prepared.Given()
                expected:=prepared.Expected(args)
                return scopedAppendMessages(out,sourceApplication(given,expected))
            }
            // Existing genuinely unmarked native compatibility route,
            // no source Vector identity inferred from raw params.
            given:=make([]ast.PExpression,0,n.Args.Len())
            for _,arg:=range n.Args.Values(){if arg.IsDefined(){given=append(given,arg.Get())}}
            var expected []st.Type
            for i,arg:=range f.Args(){
                if i>=n.Args.Len()||n.Args.At(i).IsDefined(){expected=append(expected,arg)}
            }
            if len(given)==0&&len(expected)==0{return out}
            result:=o.assignability.MultiResultIn(s,t.argTypesIn(s,given),expected,mayInit).AsError(n)
            return scopedAppendMessages(out,scopedAppendMessages(result,t.argsMessagesIn(s,given)))
        }
    case *st.AbstractType:
        given:=st.ScopedSourceFlattenPredConstructorArgs(n.Args)
        if given.Len()!=n.Args.Len(){
            return scopedAppendMessages(out,sourceGhostError(n,"partial application is not supported for built-in predicates",true).values())
        }
        givenArgTypes:=st.ScopedSourceMapInvocationTypes(given,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
        rule:=scopedAbstractRuleOf(f)
        projected:=givenArgTypes.ScopedSourceValues()
        if msgs:=rule.SourceMessagesIn(s,n,givenArgTypes);len(msgs)!=0{return scopedAppendMessages(out,msgs)}
        // Original direct typing(givenArgTypes), NOT isDefinedAt + apply.
        // One actual PF guard, then the source constructor body on that
        // same retained Vector. Unsupported failed application is technical.
        if !rule.IsDefinedAtIn(s,projected){panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor AbstractType direct apply MatchError"})}
        if rule.sourceBody==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor AbstractType source body"})}
        fn:=rule.sourceBody(s,givenArgTypes)
        if fn==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor source FunctionT"})}
        expected,known:=fn.ScopedSourceFunctionVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate constructor AbstractType expected Vector"})}
        if fn.Result()==st.AssertionT{
            // Original givenArgs.map(exprType) is a distinct later map.
            return scopedAppendMessages(out,sourceApplication(given,expected))
        }
        return scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("expected function type for resolved AbstractType but got %v",fn),true).values())
    }
    var id *ast.PIdnUse
    switch base:=n.Id.(type) {
    case *ast.PFPredBase: id=base.Id
    case *ast.PDottedBase: id=base.GetID()
    }
    return scopedAppendMessages(out,sourceGhostError(n,fmt.Sprintf("expected base of function type, got %v of type %v",id,typ),true).values())
}

// Shared by expression unfolding and the independent scoped fold/unfold
// statement tranche. That tranche owns scopedFoldableIn.
func (t *scopedExprSafety) unfoldingIn(s *sourcebase.AttributeScope,n *ast.PUnfolding) []sourcebase.Message {
    o:=t.owner
    out:=scopedAppendMessages(o.typeSafety.isExpr.OutIn(s,n.Op),o.IsPureExprIn(s,n.Op))
    out=scopedAppendMessages(out,o.scopedFoldableIn(s,n.Pred))
    label:=fmt.Sprintf("unfolding predicate expression instance %v not supported",n.Pred)
    resolved,_:=o.ambiguity.ResolveIn(s,n.Pred.Pred)
    _,predExp:=resolved.(*ap.PredExprInstance)
    return scopedAppendMessages(out,sourceGhostError(n.Pred,label,predExp).values())
}
