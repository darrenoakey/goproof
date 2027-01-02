// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original actual Explicit collection first-list elems source product.
package silver
import("reflect";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalavalue")
func sourceExplicitCollectionEqual(a,b Exp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    u,uk:=sourceExplicitCollectionFields(a);v,vk:=sourceExplicitCollectionFields(b)
    if !uk||!vk||equal==nil{return false,false}
    if reflect.TypeOf(a)!=reflect.TypeOf(b){return false,true}
    if a==b{return true,true}
    return sourcewriterlist.Equal(u.elems,v.elems,equal)
}
func sourceExplicitCollectionHash(x Exp,hash func(Exp)(uint32,bool))(uint32,bool){
    o,known:=sourceExplicitCollectionFields(x);if !known||hash==nil{return 0,false}
    h,known:=sourcewriterlist.Hash(o.elems,hash);if !known{return 0,false}
    var tag string
    switch x.(type){
    case *ExplicitSeq:tag="ExplicitSeq"
    case *ExplicitSet:tag="ExplicitSet"
    case *ExplicitMultiset:tag="ExplicitMultiset"
    case *ExplicitMap:tag="ExplicitMap"
    default:return 0,false
    }
    return scalavalue.ScalaCaseClassValueHash(tag,h)
}
func sourceExplicitCollectionTransform(x Exp,next func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(Exp,bool){
    o,known:=sourceExplicitCollectionFields(x);if !known||next==nil||equal==nil{return nil,false}
    var raw []Exp
    switch v:=x.(type){
    case *ExplicitSeq:raw=v.elems
    case *ExplicitSet:raw=v.elems
    case *ExplicitMultiset:raw=v.elems
    case *ExplicitMap:raw=v.elems
    default:return nil,false
    }
    c:=x.Children();if len(c)!=1||!sourceProgramMetadataSlot(c[0],raw,o.elems){return nil,false}
    mapped,known:=sourcewriterlist.MapQualified(o.elems,next);if !known{return nil,false}
    c=x.Children();if len(c)!=1||!sourceProgramMetadataSlot(c[0],raw,o.elems){return nil,false}
    same,known:=sourcewriterlist.Equal(o.elems,mapped,equal);if !known{return nil,false}
    if same{return x,true}
    _=RewritableObj.primaryConstructors(x)
    return sourceExplicitCollectionRecreate(x,mapped,x.Pos(),x.Info(),x.ErrT())
}
