// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala56/150–175 actual PNode.children/nodes/toVector,
// selected direct first-list scalar/Option/List/group/delimited fields.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
// Actual nodes(parent,v) PNode singleton, or selected ND product
// containing actual source Option of separator PReserved; no arbitrary
// native Product, slice, or unqualified generic reflection fallback.
func sourcePNodeSelectedValue(v any,emit func(PNode)bool)bool{
    if n,ok:=v.(PNode);ok{return sourcePNodeOwned(n)&&emit(n)}
    if nd,ok:=v.(*ND[rt.Option[*PReserved]]);ok{
        if !sourceParserNDKnown(nd){return false}
        opt:=nd.sourceDelimiter.value
        if opt.IsEmpty(){return true}
        return emit(opt.Get())
    }
    if choice,ok:=v.(*sourcePNewFieldChoice);ok{
        // Actual retained Scala Left(star) or Right(fields)
        // product has a single source payload.
        if !choice.known(){return false}
        if choice.star!=nil{return emit(choice.star)}
        return emit(choice.fields)
    }
    if choice,ok:=v.(*sourceOldLabelChoice);ok{
        if !choice.known(){return false}
        if choice.lhs!=nil{return emit(choice.lhs)}
        return emit(choice.ref)
    }
    return false
}
func(x *PGrouped[T])sourceResolverChildFields(emit func(PNode)bool)bool{
    if !sourcePNodeOwned(x){return false}
    // Original actual Product slots l,inner,r. Inner selected PNode
    // only; independently retained Either/new and tuple groups held.
    return emit(x.L())&&sourcePNodeSelectedValue(x.Inner(),emit)&&emit(x.R())
}
func(x *PDelimited[T,D])sourceResolverChildFields(emit func(PNode)bool)bool{
    o,k:=sourcePDelimitedFields(x);if !k{return false}
    // Original custom product first Option, inner List of actual
    // Tuple2(delimiter,term), then last Option; never toSeq projection.
    if !o.first.IsEmpty()&&!sourcePNodeSelectedValue(o.first.Get(),emit){return false}
    if !sourcewriterlist.Forall(o.inner,func(p *sourcePDelimitedPair[T,D])bool{
        return p!=nil&&sourcePNodeSelectedValue(p.delimiter,emit)&&sourcePNodeSelectedValue(p.term,emit)
    }){return false}
    return o.end.IsEmpty()||sourcePNodeSelectedValue(o.end.Get(),emit)
}
type sourcePNodeChildFields interface{sourceResolverChildFields(func(PNode)bool)bool}
// Actual subnodesSeq producer only, no eager duplicate lazy cache.
// Return canonical empty or distinct actual Vector after complete
// flattened child traversal; physical backing held.
func sourceResolverPNodeChildren(n PNode)(sourcewritervec.SourceWriterEffectVector[PNode],bool){
    var no sourcewritervec.SourceWriterEffectVector[PNode]
    if !sourcePNodeOwned(n){return no,false}
    empty:=sourcewritervec.EmptySourceVector[PNode]()
    if _,leaf:=n.(PLeaf);leaf{return empty,true}
    var values []PNode
    emit:=func(v PNode)bool{
        if !sourcePNodeOwned(v){return false}
        values=append(values,v);return true
    }
    known:=true
    switch x:=n.(type){
    case *PProgram:
        o,k:=sourcePProgramFields(x);if !k{return no,false}
        known=sourcewriterlist.Forall(o.imported,func(p *PProgram)bool{return emit(p)})&&sourcewriterlist.Forall(o.members,func(m PMember)bool{return emit(m)})
    case *PSeqn:
        o,k:=sourcePSeqnFields(x);if !k{return no,false}
        known=emit(o.group)
    case *PVars:
        o,k:=sourcePVarsFields(x);if !k{return no,false}
        known=emit(x.Keyword())&&emit(o.vars)
        if known&&!o.init.IsEmpty(){v:=o.init.Get();known=v!=nil&&emit(v.op)&&emit(v.rhs)}
    case *PAssign:
        o,k:=sourcePAssignmentFields(x);if !k{return no,false}
        known=emit(o.targets)
        if known&&!o.op.IsEmpty(){known=emit(o.op.Get())}
        if known{known=emit(o.rhs)}
    case *PCall:
        o,k:=sourcePCallFields(x);if !k{return no,false}
        known=emit(o.id)&&emit(o.args)
        if known&&!o.annotation.IsEmpty(){v:=o.annotation.Get();known=v!=nil&&emit(v.colon)&&emit(v.typ)}
    case *PIdnUseExp:
        known=emit(x.Idnref())
    case *PFieldAccess:
        known=emit(x.Rcv())&&emit(x.Dot())&&emit(x.FieldIdnref())
    case *PFormalArgDecl,*PFormalReturnDecl,*PLogicalVarDecl,*PLocalVarDecl,*PFieldDecl:
        d:=n.(PDeclaration);typed:=d.(sourceResolverTypedDecl)
        known=emit(d.Idndef())&&emit(typed.C())&&emit(typed.Typ())
    case *PTypeVarDecl:
        known=emit(x.Idndef())
    case *PPrimitiv[*IntObjT],*PPrimitiv[*BoolObjT],*PPrimitiv[*PermObjT],*PPrimitiv[*RefObjT],*PPrimitiv[*RationalObjT]:
        r,k:=sourceResolverPrimitive(n.(PType));known=k&&emit(r)
    case sourcePNodeChildFields:
        known=x.sourceResolverChildFields(emit)
    default:
        recognized,k:=sourceResolverMemberChildren(n,emit)
        if !recognized{recognized,k=sourceResolverFixedChildren(n,emit)}
        if !recognized{return no,false}
        known=k
    }
    if !known{return no,false}
    return sourcewritervec.BuildFrom(empty,values)
}
