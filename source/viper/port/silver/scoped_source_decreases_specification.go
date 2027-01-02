// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationASTExtension.scala DecreasesSpecification primary Option fields.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDecreasesSpecificationOwner struct{
 self *DecreasesSpecification
 tuple sourceoption.Option[*DecreasesTuple]
 wildcard sourceoption.Option[*DecreasesWildcard]
 star sourceoption.Option[*DecreasesStar]
 terminationCondition,tupleCondition Exp
 comment sourcewriterlist.List[string]
}
func sourceDecreasesSpecClauseKnown(x DecreasesClause)bool{
 if w,ok:=x.(*DecreasesWildcard);ok&&sourceGlobalWildcardKnown(w){return true}
 _,known:=sourceDecreasesFields(x);return known
}
func sourceDecreasesSpecOptionKnown[A DecreasesClause](o sourceoption.Option[A])bool{
 return o.Known()&&(o.IsEmpty()||sourceDecreasesSpecClauseKnown(o.Get()))
}
func sourceDecreasesSpecificationFields(x *DecreasesSpecification)(*sourceDecreasesSpecificationOwner,bool){
 if x==nil||x.sourceSpec==nil{return nil,false}
 o:=x.sourceSpec
 if o.self!=x||!sourceDecreasesSpecOptionKnown(o.tuple)||!sourceDecreasesSpecOptionKnown(o.wildcard)||!sourceDecreasesSpecOptionKnown(o.star)||!sourceFrontendOptionMatches(o.tuple,x.tuple)||!sourceFrontendOptionMatches(o.wildcard,x.wildcard)||!sourceFrontendOptionMatches(o.star,x.star){return nil,false}
 return o,true
}
func sourceNewDecreasesSpecification(t sourceoption.Option[*DecreasesTuple],w sourceoption.Option[*DecreasesWildcard],s sourceoption.Option[*DecreasesStar])(*DecreasesSpecification,bool){
 if !sourceDecreasesSpecOptionKnown(t)||!sourceDecreasesSpecOptionKnown(w)||!sourceDecreasesSpecOptionKnown(s){return nil,false}
 // Original lazy comment and condition cells are not demanded here;
 // isCached is original constant false. Keep native projection separate.
 x:=NewDecreasesSpecification(sourceFrontendNativeOption(t),sourceFrontendNativeOption(w),sourceFrontendNativeOption(s))
 x.sourceSpec=&sourceDecreasesSpecificationOwner{self:x,tuple:t,wildcard:w,star:s}
 return x,true
}
func sourceEmptyDecreasesSpecification()(*DecreasesSpecification,bool){
 return sourceNewDecreasesSpecification(sourceoption.None[*DecreasesTuple](),sourceoption.None[*DecreasesWildcard](),sourceoption.None[*DecreasesStar]())
}

func sourceDecreasesClauseCondition(d DecreasesClause)(sourceoption.Option[Exp],bool){
 if w,ok:=d.(*DecreasesWildcard);ok&&sourceGlobalWildcardKnown(w){return w.sourceGlobalWildcard.condition,true}
 o,k:=sourceDecreasesFields(d);if !k{return sourceoption.Option[Exp]{},false};return o.cond,true
}
func sourceDecreasesConditionOrTrue(d DecreasesClause)(Exp,bool){
 c,k:=sourceDecreasesClauseCondition(d);if !k{return nil,false}
 if c.IsDefined(){return c.Get(),true}
 return NewTrueLit(NoPosition,NoInfo,NoTrafos),true
}
type sourceDecreasesConditionPair struct{tuple sourceoption.Option[*DecreasesTuple];wildcard sourceoption.Option[*DecreasesWildcard]}
func sourceDecreasesTerminationCondition(x *DecreasesSpecification)(Exp,bool){
 o,k:=sourceDecreasesSpecificationFields(x);if !k{return nil,false}
 return x.getTerminationCondition.GetQualified(func()(Exp,bool){
   // Original fresh Tuple2 before the Some/None pattern.
   pair:=&sourceDecreasesConditionPair{o.tuple,o.wildcard}
   var result Exp
   switch{
   case pair.tuple.IsDefined()&&pair.wildcard.IsDefined():
      tuple,wildcard:=pair.tuple.Get(),pair.wildcard.Get()
      left,known:=sourceDecreasesConditionOrTrue(tuple);if !known{return nil,false}
      right,known:=sourceDecreasesConditionOrTrue(wildcard);if !known{return nil,false}
      result=NewOr(left,right,NoPosition,NoInfo,NoTrafos)
   case pair.tuple.IsDefined():
      result,k=sourceDecreasesConditionOrTrue(pair.tuple.Get());if !k{return nil,false}
   case pair.wildcard.IsDefined():
      result,k=sourceDecreasesConditionOrTrue(pair.wildcard.Get());if !k{return nil,false}
   default:result=NewFalseLit(NoPosition,NoInfo,NoTrafos)
   }
   o.terminationCondition=result;return result,true
 },func(e Exp)bool{return e!=nil&&e==o.terminationCondition&&sourcePureFunctionNodeOwned(e)})
}
func sourceDecreasesTupleCondition(x *DecreasesSpecification)(Exp,bool){
 o,k:=sourceDecreasesSpecificationFields(x);if !k{return nil,false}
 return x.getTupleCondition.GetQualified(func()(Exp,bool){
   var result Exp
   if o.tuple.IsDefined(){
      d:=o.tuple.Get();fields,known:=sourceDecreasesFields(d);if !known{return nil,false}
      // Original product extractor first tupleExpressions then condition.
      _=fields.tuple
      if fields.cond.IsDefined(){result=fields.cond.Get()}else{result=NewTrueLit(NoPosition,NoInfo,NoTrafos)}
   }else{result=NewFalseLit(NoPosition,NoInfo,NoTrafos)}
   o.tupleCondition=result;return result,true
 },func(e Exp)bool{return e!=nil&&e==o.tupleCondition&&sourcePureFunctionNodeOwned(e)})
}

// Original Option.option2Iterable receiver has separate actual
// single Iterable owner on Some; None has canonical Iterable.empty.
type sourceDecreasesCommentSingle struct{value DecreasesClause}
type sourceDecreasesCommentString func(DecreasesClause)(string,bool)
func sourceDecreasesSpecificationComment(x *DecreasesSpecification,format sourceDecreasesCommentString)(sourcewriterlist.List[string],bool){
 var no sourcewriterlist.List[string]
 o,k:=sourceDecreasesSpecificationFields(x);if !k||format==nil{return no,false}
 _,k=x.comment.GetQualified(func()([]string,bool){
   // Original tuple ++ wildcard first: implicit source Iterable
   // receiver, independent suffix Option iterator, immutable List result.
   var first *sourceDecreasesCommentSingle
   if o.tuple.IsDefined(){first=&sourceDecreasesCommentSingle{o.tuple.Get()}}
   firstPending:=first!=nil;wildPending:=o.wildcard.IsDefined()
   tupleWildcard,k:=sourcewriterlist.FromIteratorQualified(func()(DecreasesClause,bool,bool){
      if firstPending{firstPending=false;return first.value,true,true}
      if wildPending{wildPending=false;return o.wildcard.Get(),true,true}
      return nil,false,true
   });if !k{return nil,false}
   // Original second List ++ Option star uses generic strict builder,
   // not List :::; complete new positive prefix even when star None.
   rest:=tupleWildcard;starPending:=o.star.IsDefined()
   all,k:=sourcewriterlist.FromIteratorQualified(func()(DecreasesClause,bool,bool){
      if !rest.IsEmpty(){v:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest);return v,true,true}
      if starPending{starPending=false;return o.star.Get(),true,true}
      return nil,false,true
   });if !k{return nil,false}
   comments,k:=sourcewriterlist.MapQualified(all,format);if !k{return nil,false}
   // Original final toSeq retains the actual immutable List.
   o.comment=comments
   return comments.Values(),true
 },func(raw []string)bool{return sourcePluginCommentProjectionMatches(o.comment,raw)})
 if !k{return no,false};return o.comment,true
}

// String native projection has value correspondence, unlike Node List
// pointer projection. Original source List owner already independently
// retained; never use the projection to infer or replace its identity.
func sourcePluginCommentProjectionMatches(list sourcewriterlist.List[string],raw []string)bool{
 if !list.Known()||list.Len()!=len(raw){return false}
 i:=0
 for rest:=list;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
   same,k:=SourceCauseStringEqual(sourcewriterlist.Head(rest),raw[i]);if !k||!same{return false};i++
 }
 return true
}
