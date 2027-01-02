// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala626–648 actual selected showType including
// partial Map getOrElse (NOT derived full map) and retained type parameters.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourcePrettyType(t Type,active map[Type]bool)(*sourcePrettyDoc,bool){
    if !sourcePureFunctionNodeOwned(t)||active[t]{return nil,false}
    active[t]=true;defer delete(active,t)
    switch x:=t.(type){
    case *BoolT:return sourcePrettyText("Bool"),true
    case *IntT:return sourcePrettyText("Int"),true
    case *RefT:return sourcePrettyText("Ref"),true
    case *PermT:return sourcePrettyText("Perm"),true
    case *InternalTypeObjT:return sourcePrettyText("InternalType"),true
    case *WandT:return sourcePrettyText("$WandType"),true
    case *SeqType:
        actual:=x.ElementType()
        prefix:=sourcePrettyText("Seq")
        elem,k:=sourcePrettyType(actual,active);if !k{return nil,false}
        return sourcePrettyConcat(prefix,sourcePrettyBrackets(elem)),true
    case *SetType:
        actual:=x.ElementType()
        prefix:=sourcePrettyText("Set")
        elem,k:=sourcePrettyType(actual,active);if !k{return nil,false}
        return sourcePrettyConcat(prefix,sourcePrettyBrackets(elem)),true
    case *MultisetType:
        actual:=x.ElementType()
        prefix:=sourcePrettyText("Multiset")
        elem,k:=sourcePrettyType(actual,active);if !k{return nil,false}
        return sourcePrettyConcat(prefix,sourcePrettyBrackets(elem)),true
    case *MapType:
        keyType,valueType:=x.KeyType(),x.ValueType()
        prefix:=sourcePrettyText("Map")
        key,k:=sourcePrettyType(keyType,active);if !k{return nil,false}
        keyed:=sourcePrettyConcat(key,sourcePrettyText(","))
        value,k:=sourcePrettyType(valueType,active);if !k{return nil,false}
        return sourcePrettyConcat(prefix,sourcePrettyBrackets(sourcePrettyConcat(keyed,value))),true
    case *TypeVar:return sourcePrettyText(x.Name()),true
    case *DomainType:
        name:=x.domainName
        var docs SourceDomainSeq[*sourcePrettyDoc]
        if scopedSourceEmptyDomainTypeKnown(x){
            // Original actual empty List.map returns same Nil, no lookup.
            docs=SourceDomainSeqList(sourcewriterlist.Nil[*sourcePrettyDoc]())
        }else if scopedSourceDomainTypeKnown(x){
            o:=x.sourceDomainType
            partial:=o.partial
            mapped,k:=sourcewriterlist.MapQualified(o.params,func(p *TypeVar)(*sourcePrettyDoc,bool){
                v,found,known:=partial.value.Get(p);if !known{return nil,false}
                if !found{v=p} // original lazy getOrElse default
                return sourcePrettyType(v,active)
            });if !k{return nil,false};docs=SourceDomainSeqList(mapped)
        }else if scopedSourceVectorDomainTypeKnown(x){
            o:=x.sourceVectorDomainType
            partial:=o.partial
            mapped,k:=sourcewritervec.Map(o.params,func(p *TypeVar)(*sourcePrettyDoc,bool){
                v,found,known:=partial.owner.source.Get(p);if !known{return nil,false}
                if !found{v=p}
                return sourcePrettyType(v,active)
            });if !k{return nil,false};docs=SourceDomainSeqVector(mapped)
        }else{return nil,false}
        // Original complete typArgs.map BEFORE text(domainName).
        prefix:=sourcePrettyText(name)
        if docs.list.Known()&&docs.list.IsEmpty()||docs.vector.Known()&&docs.vector.Len()==0{
            return sourcePrettyConcat(prefix,sourcePrettyNilDoc),true
        }
        sep:=sourcePrettyConcat(sourcePrettyChar(','),sourcePrettySpace())
        suffix,k:=sourcePrettySSep(docs,sep);if !k{return nil,false}
        return sourcePrettyConcat(prefix,sourcePrettyBrackets(suffix)),true
    // ExtensionType / unsupported concrete type owner held.
    default:return nil,false
    }
}
