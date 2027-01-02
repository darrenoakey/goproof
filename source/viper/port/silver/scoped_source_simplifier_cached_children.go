// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala274 original recurseFunc(Some(Nil)) and Strategy
// BottomUp identity map of primary slots, no nested recursion.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
 "reflect"
)
func sourceSimplifierCachedSlots(e Exp)([]any,bool){
 // Actual retained source field owner qualification plus original
 // lazy Children correspondence on selected concrete primary products.
 switch x:=e.(type){
 case *Forall,*Exists:
    q:=e.(QuantifiedExp)
    o,known:=sourceLibraryQuantifierFields(q);if !known{return nil,false}
    c:=q.Children()
    if len(c)!=3||!sourceQuantifiedProductVariableSlot(q,c[0])||!sourceQuantifiedProductTriggerSlot(q,c[1]){return nil,false}
    body,ok:=c[2].(Exp);return c,ok&&body==o.body
 case *FuncApp:
    args,known:=ScopedSourceFuncAppListArgs(x);if !known{return nil,false}
    c:=x.Children();if len(c)!=2{return nil,false}
    name,ok:=c[0].(string);if !ok||name!=x.funcname||!sourceProgramMetadataSlot(c[1],x.args,args){return nil,false}
    return c,true
 case *PredicateAccess:
    args,known:=sourcePredicateAccessListArgs(x);if !known{return nil,false}
    c:=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.args2,args){return nil,false}
    name,ok:=c[1].(string);return c,ok&&name==x.predicateName
 case *DomainFuncApp:
    if !sourceInverseEmptyMapAppKnown(x){return nil,false}
    o:=x.sourceDomainAppMapN;c:=x.Children()
    if len(c)!=3{return nil,false}
    name,ok:=c[0].(string)
    return c,ok&&name==o.name&&sourceDomainMetadataSlot(c[1],x.args,o.args)&&sourcePermissionMap1Slot(c[2],x.typVarMap)
 case *FieldAccessPredicate,*PredicateAccessPredicate:
    a:=e.(AccessPredicate)
    option,known:=ScopedSourceAccessPermissionOption(a);if !known{return nil,false}
    c:=e.Children();if len(c)!=2{return nil,false}
    loc,ok:=c[0].(ResourceAccess);if !ok||loc!=a.Loc(){return nil,false}
    native,ok:=c[1].(rt.Option[Exp]);if !ok{return nil,false}
    value,present:=native.Unpack();return c,present==option.IsDefined()&&(!present||value==option.Get())
 default:
    return sourcePermissionFixedChildren(e)
 }
}
func sourceSimplifierCachedSlotEqual(a,b any)(bool,bool){
 switch x:=a.(type){
 case []Exp:
    y,ok:=b.([]Exp);return ok&&len(x)==len(y)&&reflect.ValueOf(x).Pointer()==reflect.ValueOf(y).Pointer(),ok
 case []*LocalVarDecl:
    y,ok:=b.([]*LocalVarDecl);return ok&&len(x)==len(y)&&reflect.ValueOf(x).Pointer()==reflect.ValueOf(y).Pointer(),ok
 case []*Trigger:
    y,ok:=b.([]*Trigger);return ok&&len(x)==len(y)&&reflect.ValueOf(x).Pointer()==reflect.ValueOf(y).Pointer(),ok
 case rt.Map[*TypeVar,Type]:
    y,ok:=b.(rt.Map[*TypeVar,Type]);return ok&&x==y,ok
 case rt.Option[Exp]:
    y,ok:=b.(rt.Option[Exp]);if !ok{return false,false}
    v,vd:=x.Unpack();w,wd:=y.Unpack();return vd==wd&&(!vd||v==w),true
 default:return sourcePermissionFixedSlotEqual(a,b)
 }
}
func sourceSimplifierSkipCached(e Exp)(Node,bool){
 // Actual recursionFunc.lift matches cached Exp and returns fresh
 // Some(Nil), then Nil.toSet canonical empty, contains each direct
 // original child (no hashing/equality callback on empty).
 selected:=sourceoption.Some(sourcewriterlist.Nil[any]())
 keys,known:=scalachamp.NewOps(
    func(any)(uint32,bool){return 0,false},
    func(any,any)(bool,bool){return false,false},
    func(any,any)(bool,bool){return false,false},
 )
 if !known||!selected.Get().IsEmpty(){return nil,false}
 allowed,known:=scalachamp.Empty(keys,scalachamp.SetFactory);if !known{return nil,false}
 original,known:=sourceSimplifierCachedSlots(e);if !known{return nil,false}
 // Actual outer positive map List cells fresh, immediate builder
 // append; inner source slots unchanged and original lazy Children
 // remains an independently checked native iterator projection.
 result,known:=sourcewriterlist.MapProjectedQualified(original,func(slot any)(any,bool){
    recurse,known:=allowed.Contains(slot);if !known||recurse{return nil,false};return slot,true
 })
 if !known{return nil,false}
 repeated,known:=sourceSimplifierCachedSlots(e);if !known||len(repeated)!=result.Len(){return nil,false}
 i:=0
 if !sourcewriterlist.Forall(result,func(slot any)bool{
    same,known:=sourceSimplifierCachedSlotEqual(repeated[i],slot);i++;return known&&same
 }){return nil,false}
 return e,true
}
