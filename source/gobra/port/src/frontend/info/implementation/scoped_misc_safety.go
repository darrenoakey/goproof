// Source: MiscTyping.scala and ghost/GhostMiscTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/scalachamp"
    "unicode/utf8"
)

type scopedMiscSafety struct {
    child *scopedChildValidity
    parent scopedNodeRelation
    types *scopedTypeSafety
    a *scopedAmbiguity
    purity *scopedPurity
    assign *scopedAssignability
    entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
    expr sourcebase.ScopedEval[ast.PExpression,st.Type]
    symb sourcebase.ScopedEval[ast.PType,st.Type]
    misc sourcebase.ScopedEval[ast.PMisc,st.Type]
    underlying sourcebase.ScopedEval[st.Type,st.Type]
    mayInit sourcebase.ScopedEval[ast.PNode,bool]
    identical scopedBinaryTypes
    rawEqual scopedBinaryTypes
    member sourcebase.ScopedEval[st.TypeMember,st.Type]
    hasMethod func(*sourcebase.AttributeScope,st.Type,*ast.PIdnUse) bool
    captured sourcebase.ScopedEval[*ast.PClosureDecl,[]ast.PIdnNode]
    wellDef ScopedWellDefinedness[ast.PMisc]
}
func newScopedMiscSafety(t *scopedMiscSafety) *scopedMiscSafety {
    t.wellDef=ScopedWellDef("wellDefMisc",func(s *sourcebase.AttributeScope,n ast.PMisc) bool {
        return t.child.visitChildren(s,n)
    },t.checkIn)
    return t
}
func (t *scopedMiscSafety) checkIn(s *sourcebase.AttributeScope,n ast.PMisc) []sourcebase.Message {
    switch x:=n.(type) {
    case ast.PActualMisc: return t.actualIn(s,x)
    case ast.PGhostMisc: return t.ghostIn(s,x)
    }
    util.Violation(fmt.Sprintf("unexpected misc %v",n)); return nil
}
func (t *scopedMiscSafety) actualIn(s *sourcebase.AttributeScope,n ast.PActualMisc) []sourcebase.Message {
    switch x:=n.(type) {
    case *ast.PRange:
        out:=t.types.isExpr.OutIn(s,x.Exp)
        typ:=t.underlying(s,t.expr(s,x.Exp))
        switch y:=typ.(type) {
        case *st.ArrayT,*st.SliceT,*st.GhostSliceT,*st.MapT: return out
        case st.PointerT:
            if _,ok:=y.Elem().(*st.ArrayT); ok { return out }
        case *st.ChannelT:
            if y.Mod()==st.Recv || y.Mod()==st.Bi { return out }
        }
        return scopedAppendMessages(out,sourceGhostError(x,fmt.Sprintf("type error: got %v but expected rangeable type",typ),true).values())
    case ast.PParameter: return t.types.isType.OutIn(s,x.GetType())
    case *ast.PNamedReceiver: return t.types.isType.OutIn(s,x.Typ)
    case *ast.PUnnamedReceiver: return t.types.isType.OutIn(s,x.Typ)
    case *ast.PResult,*ast.PLiteralValue,*ast.PKeyedElement,*ast.PLitCompositeVal,*ast.PClosureDecl:
        return sourcebase.NoMessages()
    case *ast.PEmbeddedName: return t.types.isType.OutIn(s,x.Typ)
    case *ast.PEmbeddedPointer: return t.types.isType.OutIn(s,x.Typ)
    case *ast.PExpCompositeVal: return t.types.isExpr.OutIn(s,x.Exp)
    case *ast.PMethodImplementationProof: return t.methodProofIn(s,x)
    }
    util.Violation(fmt.Sprintf("unexpected actual misc %v",n)); return nil
}
func (t *scopedMiscSafety) ghostIn(s *sourcebase.AttributeScope,n ast.PGhostMisc) []sourcebase.Message {
    switch x:=n.(type) {
    case *ast.PBoundVariable,*ast.PExplicitGhostParameter,*ast.PAdtClause,*ast.PMatchStmtCase,*ast.PMatchExpCase,*ast.PMatchExpDefault,*ast.PBackendAnnotation:
        return sourcebase.NoMessages()
    case *ast.PClosureSpecInstance: return t.closureIn(s,x)
    case *ast.PTrigger:
        var out []sourcebase.Message
        for _,e:=range x.Exps.Values() { out=append(out,t.purity.WeakIn(s,e)...) }
        return out
    case *ast.PFPredBase:
        switch t.entity(s,x.Id).(type) {
        case *st.FPredicate,*st.BuiltInFPredicate: return sourcebase.NoMessages()
        default: return sourceGhostError(x,"identifier "+x.Id.String()+" does not identify a predicate",true).values()
        }
    case *ast.PDottedBase:
        p,_:=t.a.ResolveIn(s,x.RecvWithId)
        switch p.(type) {
        case *ap.Predicate,*ap.ReceivedPredicate,*ap.ImplicitlyReceivedInterfacePredicate,*ap.PredicateExpr: return sourcebase.NoMessages()
        default: return sourceGhostError(x.RecvWithId,"invalid base "+x.String()+" for predicate constructor",true).values()
        }
    case *ast.PDomainAxiom:
        return scopedAppendMessages(sourceAssignmentPropertyMessages(x,t.assign.SourceAssignableResultIn(s,t.expr(s,x.Exp),st.BooleanT,false)).values(),t.purity.StrongIn(s,x.Exp))
    case *ast.PDomainFunction:
        out:=sourceGhostError(x,"Uninterpreted functions must have exactly one return argument",x.Result.Outs.Len()!=1).values()
return scopedAppendMessages(out,scopedSourceNonVariadicArguments(x.Args))
    case ast.PMatchPattern:
        switch m:=x.(type) {
        case *ast.PMatchAdt:
            clause,fields:=m.Clause,m.Fields
            a,ok:=t.symb(s,clause).(*st.AdtClauseT)
            if !ok{util.Violation("Pattern matching only works on ADT Literals")}
            // Actual fields.map(typ) full before independent clause fields
            // map(_._2), then mayInit and strict shorter zip.
            fieldTypes:=st.ScopedSourceMapMatchPatternTypes(fields,func(f ast.PMatchPattern)st.Type{return t.misc(s,f)})
            expected:=a.ScopedSourceAdtFieldTypes()
            mayInit:=t.mayInit(s,m)
            expectedSize,known:=expected.ScopedSourceSize();if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ADT match field type Vector"})}
            fieldSize,known:=fieldTypes.ScopedSourceSize();if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ADT pattern type Vector"})}
            out:=sourceGhostError(m,fmt.Sprintf("Expected %d patterns, but got %d",expectedSize,fieldSize),expectedSize!=fieldSize).values()
            if !fieldTypes.ScopedSourceZipForEach(expected,func(f,want st.Type){
                out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(m,t.assign.SourceAssignableResultIn(s,f,want,mayInit)).values())
            }){panic(scopedReceiverCollectionUnavailable{stage:"actual ADT match type Vector zip"})}
            return out
        case *ast.PMatchValue: return t.purity.StrongIn(s,m.Lit)
        default: return sourcebase.NoMessages()
        }
    case *ast.PImplementationProofPredicateAlias: return t.predicateAliasIn(s,x)
    }
    util.Violation(fmt.Sprintf("unexpected ghost misc %v",n)); return nil
}

func (t *scopedMiscSafety) closureIn(s *sourcebase.AttributeScope,n *ast.PClosureSpecInstance) []sourcebase.Message {
    id:=n.Func
    p,_:=t.a.ResolveIn(s,id)
    var args ast.SourceParameterVector
    switch x:=p.(type){
    case *ap.ClosureSpec:args=x.Symb.ScopedSourceArgsVector()
    case *ap.Closure:
        if n.Params.Len()!=0&&len(t.captured(s,x.Symb.Lit.Decl))!=0{
            return sourceGhostError(n,"function literal "+x.Symb.Lit.Id.Get().String()+" captures variables, so it cannot be used to derive a parametrized spec instance",true).values()
        }
        args=x.Symb.ScopedSourceArgsVector()
    case *ap.Function:
        return sourceGhostError(id,"function "+id.String()+" cannot be used as a closure spec; closure specs have to be declared with 'spec' instead of 'func'",true).values()
    default:
        return sourceGhostError(id,"identifier "+id.String()+" does not identify a closure spec declaration or a named function literal",true).values()
    }
    // Original actual retained args getter BEFORE expression type/cast, then
    // strict shorter zip builds all parameter-first pairs before validation.
    fn:=rt.As[*st.FunctionT](t.a.ExprOrTypeTypeIn(s,id))
    types,known:=fn.ScopedSourceFunctionVector()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec well-defined source FunctionT args"})}
    pairs:=st.ScopedSourceZipClosureParamTypes(args,types)
    return t.closureParamsIn(s,n,pairs)
}

func(t *scopedMiscSafety)closureParamsIn(s *sourcebase.AttributeScope,n *ast.PClosureSpecInstance,pairs st.ScopedSourceClosureParamTypePairs)[]sourcebase.Message{
    // Source wellDefClosureSpecInstanceParams case PClosureSpecInstance:
    // first size, then independent paramKeys.isEmpty and size guard.
    fName,ps:=n.Func,n.Params
    if ps.Len()>pairs.ScopedSourceSize(){
        return sourceGhostError(n,fmt.Sprintf("spec instance %v has too many parameters (more than the arguments of function %v)",n,fName),true).values()
    }
    var out []sourcebase.Message
    if n.ParamKeys().Len()==0{
        // Strict zip completed before assignability callbacks.
        exps:=n.ParamExprs()
        count:=min(exps.Len(),pairs.ScopedSourceSize())
        type positionalPair struct{exp ast.PExpression;typ st.Type}
        zipped:=make([]*positionalPair,count)
        for i:=range zipped{_,typ:=pairs.ScopedSourceAt(i);zipped[i]=&positionalPair{exp:exps.At(i),typ:typ}}
        for _,pair:=range zipped{
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(pair.exp,t.assign.SourceAssignableResultIn(s,t.expr(s,pair.exp),pair.typ,false)).values())
        }
        return out
    }
    if n.ParamKeys().Len()!=ps.Len(){return sourceGhostError(n,"mixture of 'field:expression' and 'expression' elements in closure spec instance",true).values()}

    // Original collect of (name,type) completely precedes toMap. Closed
    // source String value keys, no exposed representative or ref shortcut.
    type namedType struct{name string;typ st.Type}
    var collected []*namedType
    for i:=0;i<pairs.ScopedSourceSize();i++{
        param,typ:=pairs.ScopedSourceAt(i)
        if name,ok:=scopedNamedParam(param);ok{collected=append(collected,&namedType{name,typ})}
    }
    keyOps,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return a==b,true},
        func(a,b string)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec named arg key law"})}
    mapOps,known:=scalachamp.NewMapOps(keyOps,func(a,b st.Type)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec named arg map law"})}
    builder,known:=scalachamp.NewMapBuilder(mapOps,scalachamp.SmallMapFactory)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec named arg map builder"})}
    for _,entry:=range collected{if !builder.Add(entry.name,entry.typ){panic(scopedReceiverCollectionUnavailable{stage:"closure spec named arg map add"})}}
    byName:=builder.Result()

    // Original immutable fold tuple: seen + k before old seen.contains(k),
    // not the mutating native seen map. Pure admitted String equality has
    // no observable source reference shortcut or representative here.
    seen:=sourceClosureSpecKeysSet(ast.NewSourceBackendAnnotationValuesVectorFromBuilderResult(nil))
    keys:=n.ParamKeys()
    for i:=0;i<keys.Len();i++{
        k,known:=keys.SourceBackendAnnotationValueAt(i)
        if !known||!utf8.ValidString(k){panic(scopedReceiverCollectionUnavailable{stage:"closure spec source key occurrence"})}
        next,known:=seen.Add(k)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec immutable key addition"})}
        if sourceClosureSpecKeyContains(seen,k){out=scopedAppendMessages(out,sourceGhostError(k,"duplicate parameter key "+k,true).values())}
        seen=next
    }

    // Separate original paramKeys zip paramExprs, then zip ps. Complete
    // both strict pair vectors before any argument map lookup or typing.
    keys=n.ParamKeys()
    exps:=n.ParamExprs()
    type keyExpPair struct{key string;exp ast.PExpression}
    keyExps:=make([]*keyExpPair,min(keys.Len(),exps.Len()))
    for i:=range keyExps{
        k,known:=keys.SourceBackendAnnotationValueAt(i)
        if !known||!utf8.ValidString(k){panic(scopedReceiverCollectionUnavailable{stage:"closure spec source keyed pair"})}
        keyExps[i]=&keyExpPair{k,exps.At(i)}
    }
    type keyedParamPair struct{pair *keyExpPair;param *ast.PKeyedElement}
    zipped:=make([]*keyedParamPair,min(len(keyExps),ps.Len()))
    for i:=range zipped{zipped[i]=&keyedParamPair{pair:keyExps[i],param:ps.At(i)}}
    for _,pair:=range zipped{
        key,exp:=pair.pair.key,pair.pair.exp
        typ,present,known:=byName.Get(key)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec source named type lookup"})}
        opt:=ast.NewSourceAstNone[st.Type]()
        if present{opt=ast.NewSourceAstSome(typ)}
        if !opt.IsEmpty(){
            out=scopedAppendMessages(out,sourceAssignmentPropertyMessages(exp,t.assign.SourceAssignableResultIn(s,t.expr(s,exp),opt.Get(),false)).values())
        }else{
            out=scopedAppendMessages(out,sourceGhostError(pair.param.Key.Get(),fmt.Sprintf("could not find argument %v in the function %v",key,fName),true).values())
        }
    }
    // Actual independent paramExprs getter only after complete prior maps.
    for _,e:=range n.ParamExprs().Values(){out=scopedAppendMessages(out,t.purity.StrongIn(s,e))}
    return out
}

func scopedNamedParam(n ast.PParameter) (string,bool) {
    switch x:=n.(type) {
    case *ast.PNamedParameter: return x.Id.Name,true
    case *ast.PExplicitGhostParameter:
        if p,ok:=x.Actual.(*ast.PNamedParameter); ok { return p.Id.Name,true }
    }
    return "",false
}

func (t *scopedMiscSafety) predicateAliasIn(s *sourcebase.AttributeScope,n *ast.PImplementationProofPredicateAlias) []sourcebase.Message {
    ps:=t.parent.Apply(n)
    if len(ps)!=1 { util.Violation("Encountered ill-formed program AST") }
    ip,ok:=ps[0].(*ast.PImplementationProof)
    if !ok { util.Violation("Encountered ill-formed program AST") }
    m,ok:=t.entity(s,n.Left).(*st.MPredicateSpec)
    if !ok { return sourceGhostError(n.Left,"Left-hand side must be a predicate of the super type interface",true).values() }
    p,_:=t.a.ResolveIn(s,n.Right)
    rhs,ok:=p.(*ap.Predicate)
    if !ok { return sourceGhostError(n.Right,"Right-hand side must be a predicate (without a receiver)",true).values() }
    // Actual expected PredT receiver expression is the first source
    // argument; map the original interface parameter Vector, then prepend.
    receiver:=t.symb(s,ip.SubT)
    memberArgs:=m.ScopedSourceArgsVector()
    memberCtx:=m.Context().(scopedIdContext)
    wantArgs:=st.ScopedSourceMapParameterTypes(memberArgs,func(a ast.PParameter)st.Type{return memberCtx.MiscTypeIn(s,a)})
    want:=st.ScopedSourceNewPredT(wantArgs.ScopedSourcePrepended(receiver))
    implArgs:=rhs.Symb.ScopedSourceArgsVector()
    implCtx:=rhs.Symb.Context().(scopedIdContext)
    gotArgs:=st.ScopedSourceMapParameterTypes(implArgs,func(a ast.PParameter)st.Type{return implCtx.MiscTypeIn(s,a)})
    got:=st.ScopedSourceNewPredT(gotArgs)
    return sourceGhostError(n.Right,fmt.Sprintf("Right-hand side must have signature %v, but has signature %v",want,got),!t.identical(s,want,got)).values()
}

func (t *scopedMiscSafety) methodProofIn(s *sourcebase.AttributeScope,n *ast.PMethodImplementationProof) []sourcebase.Message {
    // Original pure-member precheck independently consumes body before
    // entity or any signature/receiver/body-property work.
    if n.IsPure{
        body:=n.Body
        if body.IsDefined(){
            block:=body.Get().Second()
            stmts:=block.NonEmptyStmts()
            var messages []sourcebase.Message
            var ret *ast.PReturn
            if stmts.Len()==1{ret,_=stmts.At(0).(*ast.PReturn)}
            if ret!=nil&&ret.Exps.Len()==1{messages=t.purity.StrongIn(s,ret.Exps.At(0))}else{
                messages=sourceGhostError(block,"For now, the body of a pure block is expected to be a single return with a pure expression, got "+scopedStmtVector(stmts.Values())+" instead",true).values()
            }
            if len(messages)!=0{return messages}
        }
    }
    e:=t.entity(s,n.Id)
    spec,ok:=e.(*st.MethodSpec)
    if !ok{util.Violation(fmt.Sprintf("expected a method signature of an interface, but got %v",e))}
    params:=st.ScopedSourceMapParameterTypes(n.Args,func(a ast.PParameter)st.Type{return t.misc(s,a)})
    implSig:=st.ScopedSourceNewFunctionT(params,t.misc(s,n.Result))
    specSig:=t.member(s,spec)
    matchingSignature:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("implementation proof and interface member have a different signature (should be '%v', but is %v nad %t)",specSig,implSig,t.rawEqual(s,implSig,specSig))},!t.identical(s,implSig,specSig))
    matchingPure:=property.ScopedSourceFailedProp(func()string{return "The pure annotation does not match with the pure annotation of the interface member"},n.IsPure!=spec.IsPure())
    receiverHasMethod:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("The type %v does not have member %v",n.Receiver.GetType(),n.Id)},!t.hasMethod(s,t.misc(s,n.Receiver),n.Id))
    shape,known:=scopedImplementationProofShape(n)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual method implementation proof equality/product"})}
    result:=matchingSignature.And(matchingPure).And(receiverHasMethod).And(shape)
    label,failed:=result.ScopedSourceReasonText(func()string{return "invalid method of an implementation proof"})
    return sourceGhostError(n,label,failed).values()
}
