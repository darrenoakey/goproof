// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Ast.scala337–351 Info.getUniqueInfo, selected concrete
// DecreasesSpecification / RefuteInfo ClassTag demand.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourcePluginInfoKnown(info Info)bool{
 switch x:=info.(type){
 case *DecreasesSpecification:_,k:=sourceDecreasesSpecificationFields(x);return k
 case *RefuteInfo:_,k:=sourceRefuteInfoFields(x);return k
 case *Transformed:return sourceMethodTransformedKnown(x)
 case *ConsInfo:if x!=nil&&x.sourcePluginPair!=nil{_,k:=sourcePluginInfoPairFields(x);return k};return sourceAnnotationInfoAdmitted(info)
 case *SynthesizedT:return x==Synthesized
 case *CachedT:return x==Cached
 default:return sourceAnnotationInfoAdmitted(info)
 }
}
func sourcePluginUniqueInfo[A Info](info Info,active map[*ConsInfo]bool)(sourceoption.Option[A],bool){
 no:=sourceoption.None[A]()
 if !sourcePluginInfoKnown(info){return no,false}
 if t,ok:=info.(A);ok{return sourceoption.Some(t),true}
 if pair,ok:=info.(*ConsInfo);ok{
   if active[pair]{return no,false};active[pair]=true;defer delete(active,pair)
   left,k:=sourcePluginUniqueInfo[A](pair.head,active);if !k{return no,false}
   if left.IsDefined(){return sourceoption.Some(left.Get()),true}
   return sourcePluginUniqueInfo[A](pair.tail,active)
 }
 return no,true
}
func sourceDecreasesSpecificationFromNode(n Node)(*DecreasesSpecification,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 var opt sourceoption.Option[*DecreasesSpecification]
 if i,ok:=n.(Infoed);ok{
    var k bool;opt,k=sourcePluginUniqueInfo[*DecreasesSpecification](i.Info(),make(map[*ConsInfo]bool));if !k{return nil,false}
 }else{opt=sourceoption.None[*DecreasesSpecification]()}
 if opt.IsDefined(){return opt.Get(),true}
 return sourceEmptyDecreasesSpecification()
}
func sourceNodeWithRefuteInfo(n Node)(sourceoption.Option[*RefuteInfo],bool){
 if !sourcePureFunctionNodeOwned(n){return sourceoption.None[*RefuteInfo](),false}
 if i,ok:=n.(Infoed);ok{return sourcePluginUniqueInfo[*RefuteInfo](i.Info(),make(map[*ConsInfo]bool))}
 return sourceoption.None[*RefuteInfo](),true
}
