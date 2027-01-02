// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:945-1108, StmtTyping.scala returnParamsAndTypes,
// Enclosing.scala:69-89.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedContextualType struct {
    owner *scopedLocalTypingOwner
    bounds util.TypeBounds
    parent scopedNodeRelation
    proof *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PClosureImplProof]]
    root *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[ast.PCodeRootWithResult]]
}

func newScopedContextualType(o *scopedLocalTypingOwner,b util.TypeBounds,parent scopedNodeRelation,d *sourcebase.Decorators[ast.PNode]) *scopedContextualType {
    return &scopedContextualType{
        owner:o,bounds:b,parent:parent,
        proof:sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.PClosureImplProof,bool) {
            x,ok:=n.(*ast.PClosureImplProof); return x,ok
        }),
        root:sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (ast.PCodeRootWithResult,bool) {
            x,ok:=n.(ast.PCodeRootWithResult); return x,ok
        }),
    }
}

// Original contextual Option result and actual retained index/tuple queries.
func sourceContextSome(t st.Type)ast.SourceAstOption[st.Type]{return ast.NewSourceAstSome(t)}
func sourceContextNone()ast.SourceAstOption[st.Type]{return ast.NewSourceAstNone[st.Type]()}
func sourceContextIndex(args ast.SourceInvokeArgsVector,expr ast.PExpression)int{
    for i:=0;i<args.Len();i++{if args.At(i)==expr{return i}}
    return -1
}
func sourceContextTypeVectorSize(v st.ScopedSourceFrontendTypeVector)int{
    n,known:=v.ScopedSourceSize()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual parameter Vector size"})}
    return n
}
func sourceContextTypeVectorLift(v st.ScopedSourceFrontendTypeVector,index int)ast.SourceAstOption[st.Type]{
    size:=sourceContextTypeVectorSize(v)
    if index<0||index>=size{return sourceContextNone()}
    return sourceContextSome(v.ScopedSourceAt(index))
}
func sourceContextTypeVectorLast(v st.ScopedSourceFrontendTypeVector)ast.SourceAstOption[st.Type]{
    size:=sourceContextTypeVectorSize(v)
    if size==0{return sourceContextNone()}
    return sourceContextSome(v.ScopedSourceAt(size-1))
}
func sourceContextFunctionVector(t *st.FunctionT)st.ScopedSourceFrontendTypeVector{
    args,known:=t.ScopedSourceFunctionVector()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual FunctionT parameter Vector"})}
    return args
}
func sourceContextPredVector(t *st.PredT)st.ScopedSourceFrontendTypeVector{
    args,known:=t.ScopedSourcePredVector()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual PredT parameter Vector"})}
    return args
}
func(t *scopedContextualType)TypeIn(s *sourcebase.AttributeScope,expr ast.PExpression)ast.SourceAstOption[st.Type]{
    parents:=t.parent.Apply(expr)
    // Original tree.parent(p) only matches a unique parent.
    if len(parents)!=1{util.Violation(fmt.Sprintf("Only the root has no parent, but got %v",expr));return sourceContextNone()}
    switch p:=parents[0].(type){
    case *ast.PShortVarDecl:
        index:=sourceContextIndex(p.Right,expr)
        if index<0||index>=p.Left.Len(){panic(scopedReceiverCollectionUnavailable{stage:"actual contextual short declaration index"})}
        id:=p.Left.At(index)
        _,wildcard:=id.(*ast.PWildcard)
        // Source lefts(index) is demanded again only after false wildcard.
        if wildcard||t.owner.IsDefIn(s,rt.As[*ast.PIdnUnk](p.Left.At(index))){return sourceContextSome(t.owner.expressions.intType)}
        return sourceContextSome(t.owner.IdTypeIn(s,id))
    case *ast.PAssignmentWithOp:
        return sourceContextSome(t.owner.ExprTypeIn(s,p.Left))
    case *ast.PAssignment:
        index:=sourceContextIndex(p.Right,expr)
        if index<0||index>=p.Left.Len(){panic(scopedReceiverCollectionUnavailable{stage:"actual contextual assignment index"})}
        lhs:=p.Left.At(index)
        if _,blank:=lhs.(*ast.PBlankIdentifier);blank{return sourceContextSome(t.owner.expressions.intType)}
        return sourceContextSome(t.owner.ExprTypeIn(s,lhs))
    case *ast.PConstSpec:
        var mapped ast.SourceAstOption[st.Type]
        if p.Typ.IsEmpty(){mapped=sourceContextNone()}else{mapped=sourceContextSome(t.owner.SymbTypeIn(s,p.Typ.Get()))}
        if mapped.IsEmpty(){return sourceContextSome(t.owner.expressions.untypedIntConst)}
        return mapped
    case *ast.PVarDecl:
        if p.Typ.IsEmpty(){return sourceContextNone()}
        return sourceContextSome(t.owner.SymbTypeIn(s,p.Typ.Get()))
    case *ast.PMake:
        return sourceContextSome(t.owner.expressions.intType)
    case *ast.PReturn:
        index:=sourceContextIndex(p.Exps,expr)
        // Actual same proof/root attributes, original independent
        // returnParamsAndTypes def. No duplicate owner/cache/map.
        r:=scopedReturnStatement{o:t.owner,proof:t.proof,root:t.root}
        pairs:=r.sourceReturnParamsAndTypesIn(s,p)
        if pairs.ScopedSourcePairSize()<=index{return sourceContextNone()}
        if index<0{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual return index"})}
        return sourceContextSome(pairs.ScopedSourcePairTypeAt(index))
    case *ast.PInvoke:
        return t.invokeIn(s,p,expr)
    case *ast.PPredConstructor:
        index:=-1
        for i:=0;i<p.Args.Len();i++{
            option:=p.Args.At(i)
            if !option.IsEmpty()&&option.Get()==expr{index=i;break}
        }
        if index<0{util.Violation(fmt.Sprintf("violation of assumption: a numeric expression %v does not occur as an argument of its parent %v",expr,p))}
        ty:=t.owner.MiscTypeIn(s,p.Id)
        switch base:=ty.(type){
        case *st.FunctionT:
            args:=sourceContextFunctionVector(base)
            if base.Result()==st.AssertionT{
                if index>=sourceContextTypeVectorSize(args){panic(scopedReceiverCollectionUnavailable{stage:"actual contextual predicate constructor index"})}
                return sourceContextSome(args.ScopedSourceAt(index))
            }
        case *st.AbstractType:return sourceContextNone()
        default:if ty==st.UnknownType{return sourceContextNone()}
        }
        util.Violation(fmt.Sprintf("This case should be unreachable, but got %v",ty))
    case ast.PStatement:
        return sourceContextSome(t.owner.expressions.intType)
    case ast.PCompositeVal:
        return t.compositeIn(s,p)
    }
    return sourceContextNone()
}
func(t *scopedContextualType)invokeIn(s *sourcebase.AttributeScope,n *ast.PInvoke,expr ast.PExpression)ast.SourceAstOption[st.Type]{
    index:=func(args ast.SourceInvokeArgsVector)int{
        i:=sourceContextIndex(args,expr)
        if i<0{util.Violation(fmt.Sprintf("violation of assumption: a numeric expression %v does not occur as an argument of its parent %v",expr,n))}
        return i
    }
    p,_:=t.owner.ambiguity.ResolveIn(s,n)
    switch r:=p.(type){
    case *ap.FunctionCall:
        args,known:=r.ScopedSourceArgs()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual FunctionCall args Vector"})}
        i:=index(args)
        ty:=t.owner.ambiguity.ExprOrTypeTypeIn(s,n.Base)
        switch fun:=ty.(type){
        case *st.FunctionT:
            params:=sourceContextFunctionVector(fun)
            if i>=sourceContextTypeVectorSize(params)-1{
                last:=sourceContextTypeVectorLast(params)
                if !last.IsEmpty(){
                    if _,variadic:=last.Get().(*st.VariadicT);variadic{
                        // Original second lastOption.map, distinct source
                        // Option value and actual variadic element demand.
                        again:=sourceContextTypeVectorLast(params)
                        if again.IsEmpty(){return sourceContextNone()}
                        return sourceContextSome(rt.As[*st.VariadicT](again.Get()).Elem())
                    }
                }
            }
            return sourceContextTypeVectorLift(params,i)
        case *st.AbstractType:return sourceContextNone()
        default:
            if ty==st.UnknownType{return sourceContextNone()}
            util.Violation(fmt.Sprintf("This case should be unreachable, but got %v",ty))
        }
    case *ap.PredicateCall:
        args,known:=r.ScopedSourceArgs()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual PredicateCall args Vector"})}
        i:=index(args)
        ty:=t.owner.ambiguity.ExprOrTypeTypeIn(s,n.Base)
        switch fun:=ty.(type){
        case *st.FunctionT:
            params:=sourceContextFunctionVector(fun)
            if fun.Result()==st.AssertionT{return sourceContextTypeVectorLift(params,i)}
        case *st.AbstractType:return sourceContextNone()
        default:if ty==st.UnknownType{return sourceContextNone()}
        }
        util.Violation(fmt.Sprintf("This case should be unreachable, but got %v",ty))
    case *ap.PredExprInstance:
        args,known:=r.ScopedSourceArgs()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual contextual PredExprInstance args Vector"})}
        i:=index(args)
        ty:=t.owner.ExprTypeIn(s,r.Base)
        if pred,ok:=ty.(*st.PredT);ok{return sourceContextTypeVectorLift(sourceContextPredVector(pred),i)}
        util.Violation(fmt.Sprintf("predicate expression instance has base %v with unsupported type %v",r.Base,ty))
    }
    return sourceContextNone()
}
func(t *scopedContextualType)compositeIn(s *sourcebase.AttributeScope,comp ast.PCompositeVal)ast.SourceAstOption[st.Type]{
    parents:=t.parent.Apply(comp)
    if len(parents)!=1{return sourceContextNone()}
    keyed,ok:=parents[0].(*ast.PKeyedElement)
    if !ok||!ast.ScopedAstCaseClassEqual(keyed.Exp,comp){return sourceContextNone()}
    parents=t.parent.Apply(keyed)
    if len(parents)!=1{return sourceContextNone()}
    value,ok:=parents[0].(*ast.PLiteralValue)
    if !ok{return sourceContextNone()}
    parents=t.parent.Apply(value)
    if len(parents)!=1{return sourceContextNone()}
    lit,ok:=parents[0].(*ast.PCompositeLit)
    if !ok{return sourceContextNone()}
    switch ty:=lit.Typ.(type){
    case *ast.PSequenceType:return sourceContextSome(t.owner.SymbTypeIn(s,ty.Elem))
    case *ast.PSetType:return sourceContextSome(t.owner.SymbTypeIn(s,ty.Elem))
    case *ast.PMultisetType:return sourceContextSome(t.owner.SymbTypeIn(s,ty.Elem))
    case *ast.PSliceType:return sourceContextSome(t.owner.SymbTypeIn(s,ty.Elem))
    case *ast.PGhostSliceType:return sourceContextSome(t.owner.SymbTypeIn(s,ty.Elem))
    case *ast.PArrayType:return sourceContextSome(t.owner.SymbTypeIn(s,ty.Elem))
    }
    return sourceContextNone()
}
