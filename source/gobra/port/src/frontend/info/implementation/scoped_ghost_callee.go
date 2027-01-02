// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostAssignability.scala:22-30,146-238; BuiltInMemberTyping.scala:178-234,256.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    gs "gobra-direct/frontend/info/implementation/typing/ghost/separation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

func (g *scopedGhostLocationOwner) ParamIn(s *sourcebase.AttributeScope,p ast.PParameter) bool {
    return scopedGhostValue(g.param.ApplyIn(s,p),"ghost classification on unsafe node")
}

func (g *scopedGhostLocationOwner) paramInContext(s *sourcebase.AttributeScope,c st.ExternalTypeInfo,p ast.PParameter) bool {
    if c==g.o.assignability.local { return g.ParamIn(s,p) }
    return g.parameter(s,c,p)
}

// GhostAssignability.scala165–177: keep the original explicit result
// if the independent implicit-ghost query is false. In the true arm
// demand toTuple.isEmpty first; only nonempty demands lazy length and
// creates an actual Seq.fill(...)(true).toVector.
func(g *scopedGhostLocationOwner)CalleeArgsIn(s *sourcebase.AttributeScope,call *ap.FunctionCall)gs.GhostType{
    explicit:=g.explicitCalleeArgsIn(s,call)
    implicitly:=g.CallImplicitlyGhostIn(s,call)
    if implicitly && gs.ScopedSourceGhostTupleIsEmpty(explicit){return gs.ScopedSourceIsGhost()}
    if implicitly{return gs.ScopedSourceGhostSeqFillToVector(explicit.Length())}
    return explicit
}

// GhostAssignability.scala201–204 constructs the actual fresh GhostType
// after the explicitly ghost/implicit ghost short circuit.
func(g *scopedGhostLocationOwner)CalleeGhostIn(s *sourcebase.AttributeScope,call *ap.FunctionCall)gs.GhostType{
    explicitly:=call.Callee.Ghost()
    return gs.ScopedSourceGhost(explicitly || g.CallImplicitlyGhostIn(s,call))
}

func (g *scopedGhostLocationOwner) CallImplicitlyGhostIn(s *sourcebase.AttributeScope,call *ap.FunctionCall) bool {
    // Deliberately evaluate argument compatibility before testing IsPure.
    flags:=gs.ScopedSourceGhostTuple(g.explicitCalleeArgsIn(s,call))
    msgs:=g.SourceArgsAssignableIn(s,call,flags)
    return call.Callee.IsPure() && msgs.len()!=0
}

func (g *scopedGhostLocationOwner) ArgsAssignableIn(s *sourcebase.AttributeScope,call *ap.FunctionCall,args []bool) []sourcebase.Message {
    rights:=call.Args()
    var out []sourcebase.Message
    add:=func(ghost,target bool) {
        out=append(out,sourcebase.ErrorMessage(call.Callee.CalleeID(),"ghost error: ghost cannot be assigned to non-ghost",ghost && !target)...)
    }
    switch property.NonStrictAssignMode(len(args),len(rights)) {
    case property.Single:
        for i,r:=range rights { add(g.ResultTypingIn(s,r).IsGhost(),args[i]) }
    case property.Multi:
        r:=g.ResultTypingIn(s,rights[0])
        for i,p:=range args { add(r.IsIdxGhost(i),p) }
    case property.Variadic:
        if len(args)-1==len(rights) {
            for i,r:=range rights { add(g.ResultTypingIn(s,r).IsGhost(),args[i]) }
        } else if len(rights)>=len(args) {
            for i,r:=range rights { add(g.ResultTypingIn(s,r).IsGhost(),args[min(i,len(args)-1)]) }
        } else {
            util.Violation("assignment mismatch")
        }
    default:
        util.Violation("assignment mismatch")
    }
    return out
}

func (g *scopedGhostLocationOwner) exprTypesIn(s *sourcebase.AttributeScope,exprs []ast.PExpression) []st.Type {
    types:=make([]st.Type,len(exprs))
    for i,e:=range exprs { types[i]=g.o.ExprTypeIn(s,e) }
    return types
}

func (g *scopedGhostLocationOwner) explicitCalleeArgsIn(s *sourcebase.AttributeScope,call *ap.FunctionCall) gs.GhostType {
    paramTyping:=func(args ast.SourceParameterVector,ghost bool,ctx st.ExternalTypeInfo) gs.GhostType {
        return gs.ScopedSourceGhostMapParameters(args,func(p ast.PParameter)bool{return ghost || g.paramInContext(s,ctx,p)})
    }
    switch p:=call.Callee.(type) {
    case *ap.Function: return paramTyping(p.Symb.ScopedSourceArgsVector(),p.Symb.Ghost(),p.Symb.Context())
    case *ap.Closure: return paramTyping(p.Symb.ScopedSourceArgsVector(),p.Symb.Ghost(),p.Symb.Context())
    case *ap.ReceivedMethod: return paramTyping(sourceMethodArgsVector(p.Symb),p.Symb.Ghost(),p.Symb.Context())
    case *ap.MethodExpr:
        return gs.ScopedSourceGhostPrepend(p.Symb.Ghost(),paramTyping(sourceMethodArgsVector(p.Symb),p.Symb.Ghost(),p.Symb.Context()))
    case *ap.DomainFunction: return gs.ScopedSourceIsGhost()
    case *ap.BuiltInFunction:
        return g.builtinArgGhostVectorIn(s,p.Symb.Tag(),g.sourceCallTypesIn(s,call))
    case *ap.BuiltInReceivedMethod:
        return g.builtinArgGhostVectorIn(s,p.Symb.Tag(),st.ScopedSourceTypeVector1(g.o.ExprTypeIn(s,p.Recv)))
    case *ap.BuiltInMethodExpr:
        return gs.ScopedSourceGhostPrepend(p.Symb.Ghost(),g.builtinArgGhostVectorIn(s,p.Symb.Tag(),st.ScopedSourceTypeVector1(g.o.SymbTypeIn(s,p.Typ))))
    case *ap.ImplicitlyReceivedInterfaceMethod:
        return paramTyping(p.Symb.ScopedSourceArgsVector(),p.Symb.Ghost(),p.Symb.Context())
    default:
        return gs.ScopedSourceNotGhost() // conservative unknown callee arm in pinned source
    }
}

func (g *scopedGhostLocationOwner) CalleeReturnIn(s *sourcebase.AttributeScope,call *ap.FunctionCall) gs.GhostType {
    resultTyping:=func(result *ast.PResult,ghost bool,ctx st.ExternalTypeInfo) gs.GhostType {
        return gs.ScopedSourceGhostMapParameters(result.Outs,func(p ast.PParameter)bool{
            return ghost || g.paramInContext(s,ctx,p) || g.CallImplicitlyGhostIn(s,call)
        })
    }
    switch p:=call.Callee.(type) {
    case *ap.Function: return resultTyping(p.Symb.Result(),p.Symb.Ghost(),p.Symb.Context())
    case *ap.ReceivedMethod: return resultTyping(p.Symb.Result(),p.Symb.Ghost(),p.Symb.Context())
    case *ap.MethodExpr: return resultTyping(p.Symb.Result(),p.Symb.Ghost(),p.Symb.Context())
    case *ap.DomainFunction: return gs.ScopedSourceIsGhost()
    case *ap.BuiltInFunction:
        return g.builtinReturnGhostVectorIn(s,p.Symb.Tag(),g.sourceCallTypesIn(s,call))
    case *ap.BuiltInReceivedMethod:
        return g.builtinReturnGhostVectorIn(s,p.Symb.Tag(),st.ScopedSourceTypeVector1(g.o.ExprTypeIn(s,p.Recv)))
    case *ap.BuiltInMethodExpr:
        return g.builtinReturnGhostVectorIn(s,p.Symb.Tag(),st.ScopedSourceTypeVector1(g.o.SymbTypeIn(s,p.Typ)))
    case *ap.ImplicitlyReceivedInterfaceMethod:
        return resultTyping(p.Symb.Result(),p.Symb.Ghost(),p.Symb.Context())
    default:
        return gs.ScopedSourceIsGhost() // conservative unknown callee arm in pinned source
    }
}

func scopedGhostArgs(arity int) gs.GhostType {
    b:=make([]bool,arity)
    for i:=range b { b[i]=true }
    return gs.GhostTuple(b)
}

func (g *scopedGhostLocationOwner) builtinGhostSignatureIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type,what string) *st.FunctionT {
    if _,ok:=tag.(st.GhostBuiltInMember); ok {
        // Preserve Scala typ(tag).typing.isDefinedAt(args), then a fresh
        // typ(tag).typing(args); both guards/application carry the same scope.
        if g.o.builtins.IsDefinedAtIn(s,tag,args) {
            r:=scopedAbstractRuleOf(g.o.builtins.abstractIn(s,tag))
            if fn,ok:=r.ApplyIn(s,args); ok { return fn }
            util.Violation("typing function unexpectedly undefined in "+what)
        }
    }
    util.Violation(fmt.Sprintf("%s not defined for %s",what,tag.Name()))
    return nil
}

func (g *scopedGhostLocationOwner) builtinArgGhostIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type) gs.GhostType {
    switch tag {
    case st.CloseFunctionTag: return gs.GhostTuple([]bool{false,true,true,true})
    case st.AppendFunctionTag: return gs.GhostTuple([]bool{true,false,false})
    case st.CopyFunctionTag: return gs.GhostTuple([]bool{false,false,true})
    case st.InvariantFunctionTag: return gs.GhostTuple([]bool{true})
    default: return scopedGhostArgs(len(g.builtinGhostSignatureIn(s,tag,args,"argGhostTyping").Args()))
    }
}
func (g *scopedGhostLocationOwner) builtinReturnGhostIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type) gs.GhostType {
    switch tag {
    case st.CloseFunctionTag,st.AppendFunctionTag: return scopedGhostArgs(0)
    case st.CopyFunctionTag: return gs.NotGhostType()
    case st.InvariantFunctionTag: return scopedGhostArgs(1)
    default:
        if g.builtinGhostSignatureIn(s,tag,args,"returnGhostTyping").Result()==st.VoidType { return scopedGhostArgs(0) }
        return scopedGhostArgs(1)
    }
}

// GhostAssignability.scala191–194,218–220 maps the actual retained
// argument Vector, or constructs one source receiver literal.
func(g *scopedGhostLocationOwner)sourceCallTypesIn(s *sourcebase.AttributeScope,call *ap.FunctionCall)st.ScopedSourceFrontendTypeVector{
    args,ok:=call.ScopedSourceArgs()
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual ghost callee argument Vector"})}
    return st.ScopedSourceMapInvocationTypes(args,func(e ast.PExpression)st.Type{return g.o.ExprTypeIn(s,e)})
}

// BuiltInMemberTyping.scala178–228 uses independent fresh typ(tag)
// objects on isDefinedAt and apply, but the same original argument
// Vector in both calls. Do not reuse the first AbstractType or insert
// a third guard.
func(g *scopedGhostLocationOwner)sourceBuiltinGhostSignatureIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args st.ScopedSourceFrontendTypeVector,what string)*st.FunctionT{
    if _,ok:=tag.(st.GhostBuiltInMember);ok{
        first:=g.o.builtins.abstractIn(s,tag)
        if ScopedBuiltinAbstractDefinedVectorIn(s,first,args){
            second:=g.o.builtins.abstractIn(s,tag)
            fn,known:=ScopedBuiltinAbstractApplyVectorIn(s,second,args)
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ghost builtin apply MatchError rendering"})}
            return fn
        }
    }
    util.Violation(fmt.Sprintf("%s not defined for %s",what,tag.Name()))
    return nil
}
func(g *scopedGhostLocationOwner)builtinArgGhostVectorIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args st.ScopedSourceFrontendTypeVector)gs.GhostType{
    switch tag {
    case st.CloseFunctionTag: return gs.ScopedSourceCloseGhostArguments()
    case st.AppendFunctionTag: return gs.ScopedSourceAppendGhostArguments()
    case st.CopyFunctionTag: return gs.ScopedSourceCopyGhostArguments()
    case st.InvariantFunctionTag: return gs.ScopedSourceInvariantGhostArguments()
    default:
        fn:=g.sourceBuiltinGhostSignatureIn(s,tag,args,"argGhostTyping")
        values,ok:=fn.ScopedSourceFunctionVector()
        if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual ghost builtin FunctionT args Vector"})}
        return gs.ScopedSourceGhostArgsFill(len(values.ScopedSourceValues()))
    }
}
func(g *scopedGhostLocationOwner)builtinReturnGhostVectorIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args st.ScopedSourceFrontendTypeVector)gs.GhostType{
    switch tag {
    case st.CloseFunctionTag,st.AppendFunctionTag: return gs.ScopedSourceGhostArgsFill(0)
    case st.CopyFunctionTag: return gs.ScopedSourceNotGhost()
    case st.InvariantFunctionTag: return gs.ScopedSourceGhostArgsFill(1)
    default:
        if g.sourceBuiltinGhostSignatureIn(s,tag,args,"returnGhostTyping").Result()==st.VoidType{return gs.ScopedSourceGhostArgsFill(0)}
        return gs.ScopedSourceGhostArgsFill(1)
    }
}

// Actual concrete Method SymbolTable args val, captured by its source
// constructor. Neither native Args() slice nor recomputed declaration.
func sourceMethodArgsVector(m st.Method)ast.SourceParameterVector{
    switch x:=m.(type){
    case *st.MethodImpl:return x.ScopedSourceArgsVector()
    case *st.MethodSpec:return x.ScopedSourceArgsVector()
    }
    panic(scopedReceiverCollectionUnavailable{stage:"actual method parameter Vector"})
}

// GhostAssignability.scala28–30: actual call.args and ghost flags
// are the original retained source Vector inputs to general helper.
func(g *scopedGhostLocationOwner)SourceArgsAssignableIn(s *sourcebase.AttributeScope,call *ap.FunctionCall,lefts gs.ScopedSourceGhostFlags)sourceGhostMessagesVector{
    rights,ok:=call.ScopedSourceArgs()
    if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual argsAssignable expression Vector"})}
    return scopedSourceGhostAssignTo[bool](s,g.ResultTypingIn,func(_ *sourcebase.AttributeScope,ghost,target bool)sourceGhostMessagesVector{
        return sourceGhostError(call.Callee.CalleeID(),"ghost error: ghost cannot be assigned to non-ghost",ghost&&!target)
    },rights,lefts)
}
