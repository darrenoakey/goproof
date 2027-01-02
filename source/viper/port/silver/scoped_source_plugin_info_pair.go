// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Ast.scala426–440 ConsInfo and MakeInfoPair selected source
// DecreasesSpecification and existing canonical empty-comment metadata.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourcePluginInfoPairOwner struct{self *ConsInfo;head,tail Info;comment sourcewriterlist.List[string];cached bool}
func sourcePluginInfoMarked(info Info)bool{
 switch x:=info.(type){
 case *DecreasesSpecification:return x!=nil&&x.sourceSpec!=nil
 case *RefuteInfo:return x!=nil&&x.sourceInfo!=nil
 case *Transformed:return x!=nil&&x.sourceTransformed!=nil
 case *ConsInfo:return x!=nil&&x.sourcePluginPair!=nil
 default:return false
 }
}
func sourcePluginInfoPairFields(x *ConsInfo)(*sourcePluginInfoPairOwner,bool){
 if x==nil||x.sourcePluginPair==nil||x.sourceAnnotationChainOwner!=nil{return nil,false}
 o:=x.sourcePluginPair
 return o,o.self==x&&o.head==x.head&&o.tail==x.tail&&o.cached==x.isCached&&sourcePluginCommentProjectionMatches(o.comment,x.comment)
}
func sourcePluginInfoComments(info Info,format sourceDecreasesCommentString)(sourcewriterlist.List[string],bool){
 var no sourcewriterlist.List[string]
 if !sourcePluginInfoKnown(info){return no,false}
 switch x:=info.(type){
 case *DecreasesSpecification:return sourceDecreasesSpecificationComment(x,format)
 case *RefuteInfo:o,k:=sourceRefuteInfoFields(x);if !k{return no,false};return o.comment,true
 case *Transformed:if !sourceMethodTransformedKnown(x){return no,false};return x.sourceTransformed.comment,true
 case *ConsInfo:
   if x.sourcePluginPair!=nil{o,k:=sourcePluginInfoPairFields(x);if !k{return no,false};return o.comment,true}
 case *SynthesizedT,*CachedT:return sourcewriterlist.Nil[string](),true
 }
 // Both existing source witnesses refer to original canonical List.Nil.
 // Retain that singleton, never infer a positive immutable list from
 // the ordinary native comment projection or legacy positive carrier.
 old,k:=sourceAnnotationCommentListOf(info)
 if !k||old!=sourceCommentNil{return no,false}
 return sourcewriterlist.Nil[string](),true
}
func sourcePluginMakeInfoPair(head,tail Info,format sourceDecreasesCommentString)(Info,bool){
 if !sourcePluginInfoKnown(head)||!sourcePluginInfoKnown(tail){return nil,false}
 // Original stable pattern NoInfo compares against actual singleton.
 if head==NoInfo{return tail,true}
 if tail==NoInfo{return head,true}
 // Original ConsInfo eager comment left then right, both complete,
 // independent isCached short-circuit after original concatenation.
 l,k:=sourcePluginInfoComments(head,format);if !k{return nil,false}
 r,k:=sourcePluginInfoComments(tail,format);if !k{return nil,false}
 comments:=sourcewriterlist.Concat(l,r)
 cached:=head.IsCached()||tail.IsCached()
 x:=&ConsInfo{head:head,tail:tail,comment:comments.Values(),isCached:cached}
 x.sourcePluginPair=&sourcePluginInfoPairOwner{x,head,tail,comments,cached}
 return x,true
}
