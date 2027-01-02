// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Translator.scala source SeqSlice separate Option maps and
// selected empty collection type getter order.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceTranslateSeqSlice(x *PSeqSlice,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    o,k:=sourceParserOpFields(x);if !k||o.kind!=19{return nil,false}
    s:=o.slice
    es:=goExp(s.seq)
    // Actual e.map(goExp).map(constructor).getOrElse(es).
    end:=sourceoption.None[Exp]()
    if s.e.IsDefined(){end=sourceoption.Some(goExp(s.e.Get()))}
    taken:=sourceoption.None[Exp]()
    if end.IsDefined(){v:=end.Get();taken=sourceoption.Some(meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewSeqTake(es,v,p,i,t)}))}
    ss:=es
    if taken.IsDefined(){ss=taken.Get()}
    // Independently s.map(goExp).map(constructor).getOrElse(ss).
    start:=sourceoption.None[Exp]()
    if s.s.IsDefined(){start=sourceoption.Some(goExp(s.s.Get()))}
    dropped:=sourceoption.None[Exp]()
    if start.IsDefined(){v:=start.Get();dropped=sourceoption.Some(meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewSeqDrop(ss,v,p,i,t)}))}
    if dropped.IsDefined(){return dropped.Get(),true}
    return ss,true
}
func(x *Translator)sourceTranslateEmptyCollection(e POpApp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    o,k:=sourceParserOpFields(e);if !k{return nil,false}
    if o.kind==22{
        a,ok:=e.Typ().(*PMapType);if !ok{return nil,false}
        if _,k=sourceParserCollectionFields(a);!k{return nil,false}
        key,k:=x.sourceTranslateType(a.KeyType());if !k{return nil,false}
        v,ok:=e.Typ().(*PMapType);if !ok{return nil,false}
        if _,k=sourceParserCollectionFields(v);!k{return nil,false}
        value,k:=x.sourceTranslateType(v.ValueType());if !k{return nil,false}
        return meta(func(p Position,i Info,t ErrorTrafo)Exp{return sourceMarkDerivedCollection(NewEmptyMap(key,value,p,i,t))}),true
    }
    if o.kind!=20{return nil,false}
    c,ok:=e.Typ().(PGenericCollectionType);if !ok{return nil,false}
    switch e.(type){
    case *PEmptySeq:if _,ok=c.(*PSeqType);!ok{return nil,false}
    case *PEmptySet:if _,ok=c.(*PSetType);!ok{return nil,false}
    case *PEmptyMultiset:if _,ok=c.(*PMultisetType);!ok{return nil,false}
    default:return nil,false
    }
    if _,k=sourceParserCollectionFields(c);!k{return nil,false}
    elem,k:=x.sourceTranslateType(c.ElementType().Inner());if !k{return nil,false}
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        switch e.(type){
        case *PEmptySeq:return sourceMarkDerivedCollection(NewEmptySeq(elem,p,i,t))
        case *PEmptySet:return sourceMarkDerivedCollection(NewEmptySet(elem,p,i,t))
        case *PEmptyMultiset:return sourceMarkDerivedCollection(NewEmptyMultiset(elem,p,i,t))
        }
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty collection ctor"})
    }),true
}
