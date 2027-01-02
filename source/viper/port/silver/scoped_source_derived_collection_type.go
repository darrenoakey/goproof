// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original selected Expression.scala collection result types. Concrete
// lazy owner or actual def Maplet.typ fresh derived MapType on each demand.
package silver
import("reflect";"gobra-direct/viper/rt")
type sourceDerivedCollectionOwner struct{self Exp;first,second Node;typ Type}
func sourceDerivedCollectionFields(e Exp)(Node,Node,bool){
 if !sourcePureFunctionNodeOwned(e){return nil,nil,false}
 var first,second Node
 switch x:=e.(type){
 case *EmptySeq:first=x.ElemTyp()
 case *EmptySet:first=x.ElemTyp()
 case *EmptyMultiset:first=x.ElemTyp()
 case *EmptyMap:first,second=x.KeyType(),x.ValueType()
 case *RangeSeq:first,second=x.Low(),x.High()
 case *Maplet:first,second=x.Key(),x.Value()
 case *MapDomain:first=x.Base()
 case *MapRange:first=x.Base()
 default:return nil,nil,false
 }
 if !sourcePureFunctionNodeOwned(first)||second!=nil&&!sourcePureFunctionNodeOwned(second){return nil,nil,false}
 return first,second,true
}
func sourceDerivedCollectionMarked(e Exp)bool{
 if e==nil{return false};v:=reflect.ValueOf(e);if v.Kind()!=reflect.Pointer||v.IsNil(){return false}
 c,ok:=e.(interface{sourceParsedExpBase()*expBase});return ok&&c.sourceParsedExpBase()!=nil&&c.sourceParsedExpBase().sourceDerivedCollection!=nil
}
func sourceMarkDerivedCollection(e Exp)Exp{
 a,b,k:=sourceDerivedCollectionFields(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection constructor"})}
 c,ok:=e.(interface{sourceParsedExpBase()*expBase});if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection base"})}
 base:=c.sourceParsedExpBase()
 if base==nil||base.Self()!=e||base.sourceDerivedCollection!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection owner"})}
 base.sourceDerivedCollection=&sourceDerivedCollectionOwner{self:e,first:a,second:b}
 return e
}
func sourceDerivedCollectionKnown(e Exp)(*sourceDerivedCollectionOwner,bool){
 a,b,k:=sourceDerivedCollectionFields(e);if !k||!sourceDerivedCollectionMarked(e){return nil,false}
 base:=e.(interface{sourceParsedExpBase()*expBase}).sourceParsedExpBase()
 o:=base.sourceDerivedCollection
 return o,base.Self()==e&&o.self==e&&o.first==a&&o.second==b
}
func sourceDerivedCollectionBuild(e Exp)(Type,bool){
 switch x:=e.(type){
 case *EmptySeq:return sourceNewSilverCollectionType("SeqType",x.ElemTyp())
 case *EmptySet:return sourceNewSilverCollectionType("SetType",x.ElemTyp())
 case *EmptyMultiset:return sourceNewSilverCollectionType("MultisetType",x.ElemTyp())
 case *EmptyMap:return sourceNewSilverMapType(x.KeyType(),x.ValueType())
 case *RangeSeq:return sourceNewSilverCollectionType("SeqType",Int)
 case *Maplet:
    // Original override def typ, not lazy; each call reads key then
    // value and constructs fresh actual primary MapType.
    return sourceNewSilverMapType(x.Key().Typ(),x.Value().Typ())
 case *MapDomain:
    t,k:=x.Base().Typ().(*MapType);if !k||!sourceSilverCollectionKnown(t){return nil,false}
    return sourceNewSilverCollectionType("SetType",t.KeyType())
 case *MapRange:
    t,k:=x.Base().Typ().(*MapType);if !k||!sourceSilverCollectionKnown(t){return nil,false}
    return sourceNewSilverCollectionType("SetType",t.ValueType())
 }
 return nil,false
}
func sourceDerivedCollectionType(e Exp,lazy *rt.Lazy[Type])Type{
 o,k:=sourceDerivedCollectionKnown(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection type owner"})}
 if _,ok:=e.(*Maplet);ok{
    v,k:=sourceDerivedCollectionBuild(e);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Maplet type"})};return v
 }
 v,k:=lazy.GetQualified(func()(Type,bool){
    v,k:=sourceDerivedCollectionBuild(e);if !k{return nil,false};o.typ=v;return v,true
 },func(v Type)bool{return v==o.typ&&sourceSilverCollectionKnown(v)})
 if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection type cache"})}
 return v
}

func sourceDerivedCollectionWithMeta(e Exp,second []any)(Exp,bool){
 o,k:=sourceDerivedCollectionKnown(e);if !k||len(second)!=3{return nil,false}
 c:=e.Children()
 if o.second==nil{if len(c)!=1||c[0]!=o.first{return nil,false}}else{if len(c)!=2||c[0]!=o.first||c[1]!=o.second{return nil,false}}
 p,k:=second[0].(Position);if !k{return nil,false}
 i,k:=second[1].(Info);if !k{return nil,false}
 t,k:=second[2].(ErrorTrafo);if !k{return nil,false}
 // Actual inferred mirror's selected fixed concrete constructors,
 // same original primary fields with independent second list.
 var v Exp
 switch x:=e.(type){
 case *EmptySeq:v=NewEmptySeq(x.ElemTyp(),p,i,t)
 case *EmptySet:v=NewEmptySet(x.ElemTyp(),p,i,t)
 case *EmptyMultiset:v=NewEmptyMultiset(x.ElemTyp(),p,i,t)
 case *EmptyMap:v=NewEmptyMap(x.KeyType(),x.ValueType(),p,i,t)
 case *RangeSeq:v=NewRangeSeq(x.Low(),x.High(),p,i,t)
 case *Maplet:v=NewMaplet(x.Key(),x.Value(),p,i,t)
 case *MapDomain:v=NewMapDomain(x.Base(),p,i,t)
 case *MapRange:v=NewMapRange(x.Base(),p,i,t)
 default:return nil,false
 }
 return sourceMarkDerivedCollection(v),true
}
