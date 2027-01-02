// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala731–775 actual selected primitive, collection,
// parser DomainType variable, nullary and singleton domain source.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourceTranslatorDomainParameters(d *Domain)(sourcewriterlist.List[*TypeVar],sourceoption.Option[*sourceInterpretationMap],bool){
    var no sourcewriterlist.List[*TypeVar]
    var noO sourceoption.Option[*sourceInterpretationMap]
    if sourceParsedDomainSignatureMarked(d){
        o,known:=sourceParsedDomainSignatureFields(d);if !known{return no,noO,false}
        return o.typVars,o.interpretations,true
    }
    fields,interpretation,known:=scopedSourceDomainFields(d);if !known||!fields.TypVars.list.Known(){return no,noO,false}
    return fields.TypVars.list,interpretation,true
}
func(x *Translator)sourceTranslateType(t PType)(Type,bool){
    if !sourceTranslatorMembersKnown(x)||!sourcePNodeOwned(t){return nil,false}
    switch v:=t.(type){
    case *PPrimitiv[*IntObjT],*PPrimitiv[*BoolObjT],*PPrimitiv[*RefObjT],*PPrimitiv[*PermObjT],*PPrimitiv[*RationalObjT]:
        name,known:=sourceResolverPrimitive(t);if !known{return nil,false}
        switch name.Rs(){case IntObj:return Int,true;case BoolObj:return Bool,true;case RefObj:return Ref,true;case PermObj,RationalObj:return Perm,true}
    case *PSeqType,*PSetType,*PMultisetType:
        c,ok:=t.(PGenericCollectionType);if !ok{return nil,false}
        if _,known:=sourceParserCollectionFields(c);!known{return nil,false}
        elem,known:=x.sourceTranslateType(c.ElementType().Inner());if !known{return nil,false}
        switch v:=c.(type){case *PSeqType:return sourceNewSilverCollectionType("SeqType",elem);case *PSetType:return sourceNewSilverCollectionType("SetType",elem);case *PMultisetType:return sourceNewSilverCollectionType("MultisetType",elem);default:_=v;return nil,false}
    case *PMapType:
        if _,known:=sourceParserCollectionFields(v);!known{return nil,false}
        key,known:=x.sourceTranslateType(v.KeyType());if !known{return nil,false}
        value,known:=x.sourceTranslateType(v.ValueType());if !known{return nil,false}
        return sourceNewSilverMapType(key,value)
    case *PDomainType:
        o,known:=sourceParsedDomainTypeFields(v);if !known{return nil,false}
        name:=o.domain
        member,known:=x.sourceMemberGet(name.Name());if !known{return nil,false}
        if member.IsEmpty(){
            args,known:=sourceParsedDomainTypeArgs(v);if !known{return nil,false}
            rt.Assert(args.IsEmpty(),nil)
            return NewTypeVar(name.Name()),true
        }
        d,ok:=member.Get().(*Domain);if !ok{return nil,false}
        _,interpretations,known:=sourceTranslatorDomainParameters(d);if !known{return nil,false}
        if interpretations.IsDefined(){
            name:=d.Name()
            // Independent original interpretation getter before get,
            // exact source Map owner reaches actual BackendType.
            _,again,k:=sourceTranslatorDomainParameters(d);if !k||again.IsEmpty(){return nil,false}
            return sourceNewBackendType(name,again.Get())
        }
        // Original domain.typVars receiver before independent full
        // typ.typeArgs.map(ttyp), then complete strict zip.
        params,_,known:=sourceTranslatorDomainParameters(d);if !known{return nil,false}
        args,known:=sourceParsedDomainTypeArgs(v);if !known{return nil,false}
        mapped,known:=sourcewriterlist.MapQualified(args,x.sourceTranslateType);if !known{return nil,false}
        zipped:=sourcewriterlist.ZipWith(params,mapped,func(k *TypeVar,v Type)*sourceDomainTypeBinding{return &sourceDomainTypeBinding{k,v}})
        switch{
        case zipped.IsEmpty()&&params.IsEmpty():
            // Original zip.toMap actual canonical empty map, then
            // companion name and repeat actual type parameter getter.
            partial:=ScopedSourceDomainEmptyTypeMap()
            n:=d.Name()
            current,_,known:=sourceTranslatorDomainParameters(d);if !known{return nil,false}
            return NewScopedSourceEmptyDomainType(n,partial,current)
        case zipped.Len()==1&&params.Len()==1:
            partial,known:=sourceDomainTypeMap1Build(sourcewriterlist.Head(zipped));if !known{return nil,false}
            n:=d.Name()
            current,_,known:=sourceTranslatorDomainParameters(d);if !known{return nil,false}
            return sourceDomainTypeNew(n,partial,current)
        default:
            // Remaining actual List parameters, including a partial
            // empty map and positive parameter list. Actual toMap
            // consumes the already formed fresh zipped tuples.
            partial,k:=sourceTranslatorBuildDomainMapN(zipped);if !k{return nil,false}
            n:=d.Name()
            current,_,k:=sourceTranslatorDomainParameters(d);if !k{return nil,false}
            return sourceNewListDomainType(n,partial,current)
        }
    case *PBoolWandType:return Wand,true
    case *PBoolPredicateType,*PBoolImpureType:return Bool,true
    case *PUnknown:panic(rt.NewRuntimeException("unknown type unexpected here"))
    case *PFunctionType:panic(rt.NewRuntimeException("unexpected use of internal typ"))
    }
    return nil,false
}
