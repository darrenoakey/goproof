// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostTyping.scala:64-169,191-238; GhostAssignability.scala:201-204,273-284.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// These two genuine separation edges must be bound before publishing the
// owner. Never route them through unscoped GhostSeparation compatibility API.
type scopedGhostLocationFrontier struct {
    wellSeparated sourcebase.ScopedEval[ast.PNode,bool]
    parameter func(*sourcebase.AttributeScope,st.ExternalTypeInfo,ast.PParameter) bool
}

type scopedGhostLocationOwner struct {
    o *scopedLocalTypingOwner
    scopedGhostLocationFrontier
    closureProof *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PClosureImplProof]]
    location *sourcebase.ScopedCachedAttribute[ast.PExpression,sourcebase.Option[bool]]
    locationTyping *sourcebase.ScopedCachedAttribute[ast.PExpression,sourcebase.Option[gs.GhostType]]
    expr *sourcebase.ScopedCachedAttribute[ast.PExpression,sourcebase.Option[bool]]
    exprTyping *sourcebase.ScopedCachedAttribute[ast.PExpression,sourcebase.Option[gs.GhostType]]
    result *sourcebase.ScopedCachedAttribute[ast.PExpression,sourcebase.Option[bool]]
    resultTyping *sourcebase.ScopedCachedAttribute[ast.PExpression,sourcebase.Option[gs.GhostType]]
    id *sourcebase.ScopedCachedAttribute[ast.PIdnNode,sourcebase.Option[bool]]
    param *sourcebase.ScopedCachedAttribute[ast.PParameter,sourcebase.Option[bool]]
    noPropagation *sourcebase.ScopedCachedAttribute[ast.PNode,bool]
}

func scopedGhostInference[A ast.PNode,R any](name string,safe sourcebase.ScopedEval[ast.PNode,bool],compute sourcebase.ScopedEval[A,R]) *sourcebase.ScopedCachedAttribute[A,sourcebase.Option[R]] {
    return scopedSafeMemo(name,nodeReceiver[A],func(s *sourcebase.AttributeScope,n A) bool { return safe(s,n) },
        func() sourcebase.Option[R] { return sourcebase.Option[R]{} },
        func(s *sourcebase.AttributeScope,n A) sourcebase.Option[R] { return sourcebase.Option[R]{Value:compute(s,n),Defined:true} })
}

func scopedGhostValue[A any](v sourcebase.Option[A],failure string) A {
    if !v.Defined { util.Violation(failure) }
    return v.Value
}

func newScopedGhostLocation(o *scopedLocalTypingOwner,f scopedGhostLocationFrontier,d *sourcebase.Decorators[ast.PNode]) *scopedGhostLocationOwner {
    g:=&scopedGhostLocationOwner{o:o,scopedGhostLocationFrontier:f}
    g.closureProof=sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.PClosureImplProof,bool) {
        p,ok:=n.(*ast.PClosureImplProof); return p,ok
    })
    g.location=scopedGhostInference("ghostLocationClassification",f.wellSeparated,func(s *sourcebase.AttributeScope,n ast.PExpression) bool { return g.LocationTypingIn(s,n).IsGhost() })
    g.locationTyping=scopedGhostInference("ghostLocationTyping",f.wellSeparated,g.computeLocationIn)
    g.expr=scopedGhostInference("ghostExprClassification",f.wellSeparated,func(s *sourcebase.AttributeScope,n ast.PExpression) bool { return g.ExprTypingIn(s,n).IsGhost() })
    g.exprTyping=scopedGhostInference("ghostExprTyping",f.wellSeparated,g.computeExprIn)
    g.result=scopedGhostInference("ghostExprResultClassification",f.wellSeparated,func(s *sourcebase.AttributeScope,n ast.PExpression) bool { return g.ResultTypingIn(s,n).IsGhost() })
    g.resultTyping=scopedGhostInference("ghostExprResultTyping",f.wellSeparated,g.computeResultIn)
    g.id=scopedGhostInference("ghostIdClassification",f.wellSeparated,g.computeIdIn)
    g.param=scopedGhostInference("ghostParameterClassification",f.wellSeparated,func(_ *sourcebase.AttributeScope,p ast.PParameter) bool {
        switch p.(type) {
        case ast.PActualParameter: return false
        case *ast.PExplicitGhostParameter: return true
        default: util.Violation("unexpected parameter in ghost classification"); return false
        }
    })
    g.noPropagation=&sourcebase.ScopedCachedAttribute[ast.PNode,bool]{Name:"noGhostPropagationFromChildren",Node:nodeReceiver[ast.PNode],Compute:g.computeNoPropagationIn}
    return g
}

func (g *scopedGhostLocationOwner) LocationIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
    return scopedGhostValue(g.location.ApplyIn(s,n),"ghost classification on unsafe node")
}
func (g *scopedGhostLocationOwner) LocationTypingIn(s *sourcebase.AttributeScope,n ast.PExpression) gs.GhostType {
    return gs.ScopedSourceRequireGhostType(scopedGhostValue(g.locationTyping.ApplyIn(s,n),"ghost typing on unsafe node"))
}
func (g *scopedGhostLocationOwner) ExprTypingIn(s *sourcebase.AttributeScope,n ast.PExpression) gs.GhostType {
    return gs.ScopedSourceRequireGhostType(scopedGhostValue(g.exprTyping.ApplyIn(s,n),"ghost typing on unsafe node"))
}
func (g *scopedGhostLocationOwner) ExprIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
    return scopedGhostValue(g.expr.ApplyIn(s,n),"ghost classification on unsafe node")
}
func (g *scopedGhostLocationOwner) ResultTypingIn(s *sourcebase.AttributeScope,n ast.PExpression) gs.GhostType {
    return gs.ScopedSourceRequireGhostType(scopedGhostValue(g.resultTyping.ApplyIn(s,n),"ghost typing on unsafe node"))
}
func (g *scopedGhostLocationOwner) ResultIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
    return scopedGhostValue(g.result.ApplyIn(s,n),"ghost classification on unsafe node")
}
func (g *scopedGhostLocationOwner) IdIn(s *sourcebase.AttributeScope,n ast.PIdnNode) bool {
    return scopedGhostValue(g.id.ApplyIn(s,n),"ghost classification on unsafe node")
}

func (g *scopedGhostLocationOwner) computeLocationIn(s *sourcebase.AttributeScope,n ast.PExpression) gs.GhostType {
    o:=g.o
    underlying:=func(e ast.PExpression) st.Type { return o.underlying.UnderlyingTypeIn(s,o.ExprTypeIn(s,e)) }
    switch x:=n.(type) {
    case *ast.PNamedOperand:
        return gs.ScopedSourceGhost(g.IdIn(s,x.Id))
    case *ast.PDeref:
        p,_:=o.ambiguity.ResolveIn(s,x)
        d,ok:=p.(*ap.Deref)
        if !ok { util.Violation("type-checker should only permit PDeref assignees that have the Deref pattern") }
        _,ghost:=underlying(d.Base).(*st.GhostPointerT)
        return gs.ScopedSourceGhost(ghost)
    case *ast.PDot:
        p,_:=o.ambiguity.ResolveIn(s,x)
        switch f:=p.(type) {
        case *ap.FieldSelection:
            field:=g.IdIn(s,f.Id)
            embedding:=false
            for _,seg:=range f.Path {
                if next,ok:=seg.(*resolution.Next); ok && next.Decl.Ghost() { embedding=true; break }
            }
            ty:=underlying(f.Base)
            if field || embedding { return gs.ScopedSourceIsGhost() }
            if pointer,ok:=ty.(st.PointerT); ok {
                _,ghost:=pointer.(*st.GhostPointerT)
                return gs.ScopedSourceGhost(ghost)
            }
            return g.LocationTypingIn(s,f.Base)
        case *ap.GlobalVariable:
            return gs.ScopedSourceGhost(f.Symb.Ghost())
        default:
            util.Violation("type-checker should only permit PDot assignees that are either field or global variable accesses")
        }
    case *ast.PIndexedExp:
        ty:=underlying(x.Base)
        if !o.assignability.PointerLikeIn(s,ty) { return g.LocationTypingIn(s,x.Base) }
        switch ty.(type) {
        case *st.GhostPointerT,*st.GhostSliceT: return gs.ScopedSourceIsGhost()
        default: return gs.ScopedSourceNotGhost()
        }
    default:
        return g.ExprTypingIn(s,n)
    }
    return nil
}

func (g *scopedGhostLocationOwner) computeIdIn(s *sourcebase.AttributeScope,n ast.PIdnNode) bool {
    switch e:=g.o.EntityIn(s,n).(type) {
    case *st.SingleLocalVariable:
        exp:=e.Exp()
        return e.Ghost() || (exp.IsDefined() && g.ResultIn(s,exp.Get()))
    case *st.MultiLocalVariable:
        return e.Ghost() || g.ResultTypingIn(s,e.Exp).IsIdxGhost(e.Idx)
    case *st.Closure: return true
    case st.Regular: return e.Ghost()
    default: util.Violation("expected Regular Entity"); return false
    }
}

func (g *scopedGhostLocationOwner) computeNoPropagationIn(s *sourcebase.AttributeScope,n ast.PNode) bool {
    var children []ast.PNode
    if proof,ok:=n.(ast.PProofAnnotation); ok {
        children=proof.NonGhostChildren()
    } else { children=g.o.children.child.Apply(n) }
    for _,c:=range children {
        switch x:=c.(type) {
        case ast.PIdnNode: if g.IdIn(s,x) { return false }
        case ast.PExpression: if g.ExprIn(s,x) { return false }
        case ast.PStatement,ast.PParameter,*ast.PResult:
        default: if !g.noPropagation.ApplyIn(s,x) { return false }
        }
    }
    return true
}

func (g *scopedGhostLocationOwner) computeExprIn(s *sourcebase.AttributeScope,n ast.PExpression) gs.GhostType {
    o:=g.o
    if _,ghost:=n.(ast.PGhostExpression); ghost { return gs.ScopedSourceIsGhost() }
    if _,ghost:=o.ExprTypeIn(s,n).(st.GhostType); ghost { return gs.ScopedSourceIsGhost() }
    switch x:=n.(type) {
    case *ast.PNamedOperand: return gs.ScopedSourceGhost(g.IdIn(s,x.Id))
    case *ast.PFunctionLit: return gs.ScopedSourceNotGhost()
    case *ast.PCompositeLit: if o.def.EnclosingGhostIn(s,x) { return gs.ScopedSourceIsGhost() }
    case *ast.PInvoke:
        e,ty:=o.ambiguity.ExprOrTypeIn(s,x.Base)
        resolved,_:=o.ambiguity.ResolveIn(s,x)
        if _,convert:=resolved.(*ap.Conversion); ty!=nil && convert { return gs.ScopedSourceNotGhost() }
        if e!=nil {
            switch p:=resolved.(type) {
            case *ap.FunctionCall:
                if g.closureProof.ApplyIn(s,x).Defined { return gs.ScopedSourceNotGhost() }
                return g.CalleeGhostIn(s,p)
            case *ap.ClosureCall:
                if g.closureProof.ApplyIn(s,x).Defined { return gs.ScopedSourceNotGhost() }
                spec,_:=o.ambiguity.ResolveIn(s,p.Spec.Func)
                if target,ok:=spec.(ap.ClosureSpecTarget); ok && target.GetSymb().(st.ClosureSpecTarget).SpecifiesGhostClosures() {
                    return gs.ScopedSourceIsGhost()
                }
                return g.ExprTypingIn(s,x.Base.(ast.PExpression))
            case *ap.PredicateCall: return gs.ScopedSourceIsGhost()
            }
        }
        util.Violation("expected conversion, function call, or predicate call")
    }
    return gs.ScopedSourceGhost(!g.noPropagation.ApplyIn(s,n))
}

func (g *scopedGhostLocationOwner) computeResultIn(s *sourcebase.AttributeScope,n ast.PExpression) gs.GhostType {
    o:=g.o
    x,invoke:=n.(*ast.PInvoke)
    if !invoke { return g.ExprTypingIn(s,n) }
    e,ty:=o.ambiguity.ExprOrTypeIn(s,x.Base)
    resolved,_:=o.ambiguity.ResolveIn(s,x)
    if _,convert:=resolved.(*ap.Conversion); ty!=nil && convert { return gs.ScopedSourceNotGhost() }
    if e!=nil {
        switch p:=resolved.(type) {
        case *ap.FunctionCall: return g.CalleeReturnIn(s,p)
        case *ap.PredicateCall: return gs.ScopedSourceIsGhost()
        case *ap.ClosureCall:
            spec,_:=o.ambiguity.ResolveIn(s,x.Spec.Get().Func)
            if target,ok:=spec.(ap.ClosureSpecTarget); ok {
                symb:=target.GetSymb().(st.ClosureSpecTarget)
                ghost:=symb.SpecifiesGhostClosures() || g.ExprIn(s,x.Base.(ast.PExpression))
                result:=symb.Result()
                ctx:=symb.Context()
                return gs.ScopedSourceGhostMapParameters(result.Outs,func(p ast.PParameter)bool{
                    return ghost || g.paramInContext(s,ctx,p)
                })
            }
            return gs.ScopedSourceIsGhost() // pinned conservative unmatched-spec case
        }
    }
    util.Violation("expected conversion, function call, or predicate call")
    return nil
}
