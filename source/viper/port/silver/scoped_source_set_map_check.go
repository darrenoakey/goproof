// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Expression.scala963–1038/1107–1198 actual selected set/map checks.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourceCheckMapTypePair struct{key,value Type}
func sourceCheckMapType(t Type)(sourceoption.Option[*sourceCheckMapTypePair],bool){
 if !sourcePureFunctionNodeOwned(t){return sourceoption.Option[*sourceCheckMapTypePair]{},false}
 m,ok:=t.(*MapType)
 if !ok{return sourceoption.None[*sourceCheckMapTypePair](),true}
 if !sourceSilverCollectionKnown(m){return sourceoption.Option[*sourceCheckMapTypePair]{},false}
 // Actual case-class unapply Some of fresh pair, even if the
 // subsequent pattern ignores the value field.
 return sourceoption.Some(&sourceCheckMapTypePair{m.KeyType(),m.ValueType()}),true
}
func sourceSetMapCheckParts(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 isSet:=func(get func()Exp)(bool,bool){
    t:=get().Typ();if !sourcePureFunctionNodeOwned(t){return false,false}
    _,ok:=t.(*SetType);return ok,true
 }
 isMultiset:=func(get func()Exp)(bool,bool){
    t:=get().Typ();if !sourcePureFunctionNodeOwned(t){return false,false}
    _,ok:=t.(*MultisetType);return ok,true
 }
 setType:=func(get func()Exp,label string)(sourcewriterlist.List[*ConsistencyError],bool){
    s,k:=isSet(get);if !k{return no,false}
    if !s{s,k=isMultiset(get);if !k{return no,false}}
    if !s{return sourcewriterlist.Literal(NewConsistencyError(label+rt.Str(get().Typ()),get().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 }
 binarySet:=func(left,right func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    a,b:=left().Typ(),right().Typ();same,k:=SourceTypeEqual(a,b);if !k{return no,false}
    first:=sourcewriterlist.Nil[*ConsistencyError]()
    if !same{first=sourcewriterlist.Literal(NewConsistencyError("Left and right operand types must match",left().Pos()))}
    second,k:=setType(left,"Expected SetType or MultisetType, but found ");if !k{return no,false}
    return sourcewriterlist.Concat(first,second),true
 }
 mapClass:=func(get func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    t:=get().Typ();if !sourcePureFunctionNodeOwned(t){return no,false}
    if _,ok:=t.(*MapType);!ok{return sourcewriterlist.Literal(NewConsistencyError("Expected map type but found "+rt.Str(get().Typ()),get().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 }
 mapComponent:=func(get func()Exp,want Type,label string)(sourcewriterlist.List[*ConsistencyError],bool){
    valid,k:=sourceSingletonDomainSubtype(get().Typ(),want);if !k{return no,false}
    if !valid{return sourcewriterlist.Literal(NewConsistencyError("Expected the "+label+" to be of type "+rt.Str(want)+", but found "+rt.Str(get().Typ()),get().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 }
 mapLookup:=func(base,key func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    typ:=base().Typ();opt,k:=sourceCheckMapType(typ);if !k{return no,false}
    if opt.IsEmpty(){return sourcewriterlist.Literal(NewConsistencyError("Expected map type but found "+rt.Str(typ),base().Pos())),true}
    return mapComponent(key,opt.Get().key,"key")
 }
 switch x:=e.(type){
 case *AnySetUnion:return binarySet(x.Left,x.Right)
 case *AnySetIntersection:return binarySet(x.Left,x.Right)
 case *AnySetSubset:return binarySet(x.Left,x.Right)
 case *AnySetMinus:return binarySet(x.Left,x.Right)
 case *AnySetContains:
    valid,k:=isSet(x.S);if !k{return no,false}
    if valid{
        receiver:=x.Elem()
        t,ok:=x.S().Typ().(*SetType);if !ok||!sourceSilverCollectionKnown(t){return no,false}
        valid,k=sourceSingletonDomainSubtype(receiver.Typ(),t.ElementType());if !k{return no,false}
    }
    if !valid{
        valid,k=isMultiset(x.S);if !k{return no,false}
        if valid{
           receiver:=x.Elem()
           t,ok:=x.S().Typ().(*MultisetType);if !ok||!sourceSilverCollectionKnown(t){return no,false}
           valid,k=sourceSingletonDomainSubtype(receiver.Typ(),t.ElementType());if !k{return no,false}
        }
    }
    if !valid{return sourcewriterlist.Literal(NewConsistencyError("Set type "+rt.Str(x.S().Typ())+" and element type "+rt.Str(x.Elem().Typ())+" must be compatible.",x.Elem().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 case *AnySetCardinality:return setType(x.S,"Set type expected SetType or MultisetType, but found ")
 case *MapUpdate:
    first,k:=sourceCheckPureList(x.Value());if !k{return no,false}
    typ:=x.Base().Typ();opt,k:=sourceCheckMapType(typ);if !k{return no,false}
    if opt.IsEmpty(){return sourcewriterlist.Concat(first,sourcewriterlist.Literal(NewConsistencyError("Expected map type but found "+rt.Str(typ),x.Base().Pos()))),true}
    pair:=opt.Get()
    a,k:=mapComponent(x.Key,pair.key,"key");if !k{return no,false}
    b,k:=mapComponent(x.Value,pair.value,"value");if !k{return no,false}
    // Original grouped match branch (key ++ value) before outer ++.
    return sourcewriterlist.Concat(first,sourcewriterlist.Concat(a,b)),true
 case *MapLookup:return mapLookup(x.Base,x.Key)
 case *MapContains:return mapLookup(x.Base,x.Key)
 case *MapCardinality:return mapClass(x.Base)
 case *MapDomain:return mapClass(x.Base)
 case *MapRange:return mapClass(x.Base)
 }
 return no,false
}
func sourceSetMapCheck(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !sourcePureFunctionNodeOwned(e){return no,false}
 var cell *rt.Lazy[[]*ConsistencyError]
 switch x:=e.(type){
 case *AnySetUnion:cell=&x.check
 case *AnySetIntersection:cell=&x.check
 case *AnySetSubset:cell=&x.check
 case *AnySetMinus:cell=&x.check
 case *AnySetContains:cell=&x.check
 case *AnySetCardinality:cell=&x.check
 case *MapUpdate:cell=&x.check
 case *MapLookup:cell=&x.check
 case *MapContains:cell=&x.check
 case *MapCardinality:cell=&x.check
 case *MapDomain:cell=&x.check
 case *MapRange:cell=&x.check
 default:return no,false
 }
 carrier,ok:=e.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=e{return no,false}
 _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceSetMapCheckParts(e);if !known{return nil,false}
    base.sourceConcreteCheck=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(base.sourceConcreteCheck,v)})
 return base.sourceConcreteCheck,known
}
