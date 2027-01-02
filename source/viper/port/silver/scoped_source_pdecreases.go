// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPASTExtension.scala20–65 actual PDecreasesClause
// trait fields and selected tuple/wildcard/star primary source owners.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourcePDecreasesCondition struct{keyword *PReserved;exp PExp}
type sourcePDecreasesOwner struct{
 self PDecreasesClause
 base *PDecreasesClauseBase
 tuple *PDelimited[PExp,*PReserved]
 token *PReserved
 condition sourceoption.Option[*sourcePDecreasesCondition]
 substitutions sourcewriterlist.List[PTypeSubstitution]
}
func sourcePDecreasesConditionKnown(c sourceoption.Option[*sourcePDecreasesCondition])bool{
 if !c.Known(){return false};if c.IsEmpty(){return true}
 v:=c.Get();return v!=nil&&sourcePNodeOwned(v.keyword)&&v.keyword.Rs()==PIfKeyword&&sourcePNodeOwned(v.exp)
}
func sourcePDecreasesConditionProjection(c sourceoption.Option[*sourcePDecreasesCondition])rt.Option[rt.Tuple2[*PReserved,PExp]]{
 if c.IsEmpty(){return rt.None[rt.Tuple2[*PReserved,PExp]]()}
 p:=c.Get();return rt.Some(rt.T2(p.keyword,p.exp))
}
func sourceInitPDecreases(o *sourcePDecreasesOwner,pos Pos)bool{
 b:=o.base;b.InitPExp(o.self,pos)
 // Actual inherited trait assignment Bool before independent Seq(id).
 b.typ=TypeHelper.Bool()
 id:=PTypeSubstitutionObj.Id();actual,ok:=id.(*PTypeSubstitutionImpl);if !ok{return false}
 if _,known:=sourceEmptyTypeSubstitutionFields(&actual.PTypeSubstitutionBase);!known{return false}
 o.substitutions=sourcewriterlist.Literal(id)
 b.typeSubstitutions_=o.substitutions.Values()
 b.sourceDecreases=o
 _,known:=sourcePDecreasesFields(o.self);return known
}
func sourceNewPDecreasesTuple(tuple *PDelimited[PExp,*PReserved],condition sourceoption.Option[*sourcePDecreasesCondition],pos Pos)(*PDecreasesTuple,bool){
 if _,known:=sourcePDelimitedFields(tuple);!known||!sourcePDecreasesConditionKnown(condition){return nil,false}
 x:=&PDecreasesTuple{tuple:tuple,condition:sourcePDecreasesConditionProjection(condition)}
 o:=&sourcePDecreasesOwner{self:x,base:&x.PDecreasesClauseBase,tuple:tuple,condition:condition}
 if !sourceInitPDecreases(o,pos){return nil,false};return x,true
}
func sourceNewPDecreasesWildcard(wildcard *PReserved,condition sourceoption.Option[*sourcePDecreasesCondition],pos Pos)(*PDecreasesWildcard,bool){
 if !sourcePNodeOwned(wildcard)||wildcard.Rs()!=PWildcardSym||!sourcePDecreasesConditionKnown(condition){return nil,false}
 x:=&PDecreasesWildcard{wildcard:wildcard,condition:sourcePDecreasesConditionProjection(condition)}
 o:=&sourcePDecreasesOwner{self:x,base:&x.PDecreasesClauseBase,token:wildcard,condition:condition}
 if !sourceInitPDecreases(o,pos){return nil,false};return x,true
}
func sourceNewPDecreasesStar(star *PReserved,pos Pos)(*PDecreasesStar,bool){
 if !sourcePNodeOwned(star)||star.Rs()!=StarObj{return nil,false}
 x:=&PDecreasesStar{star:star}
 o:=&sourcePDecreasesOwner{self:x,base:&x.PDecreasesClauseBase,token:star}
 if !sourceInitPDecreases(o,pos){return nil,false};return x,true
}
func sourcePDecreasesFields(x PDecreasesClause)(*sourcePDecreasesOwner,bool){
 if !sourcePNodeOwned(x){return nil,false}
 var b *PDecreasesClauseBase;var condition rt.Option[rt.Tuple2[*PReserved,PExp]]
 var token *PReserved;var tuple *PDelimited[PExp,*PReserved];var star bool
 switch n:=x.(type){
 case *PDecreasesTuple:b=&n.PDecreasesClauseBase;tuple=n.tuple;condition=n.condition
 case *PDecreasesWildcard:b=&n.PDecreasesClauseBase;token=n.wildcard;condition=n.condition
 case *PDecreasesStar:b=&n.PDecreasesClauseBase;token=n.star;star=true
 default:return nil,false
 }
 o:=b.sourceDecreases
 if o==nil||o.self!=x||o.base!=b||o.tuple!=tuple||o.token!=token||b.typ!=TypeHelper.Bool()||!sourceProgramListMatches(o.substitutions,b.typeSubstitutions_)||o.substitutions.Len()!=1{return nil,false}
 sub,ok:=sourcewriterlist.Head(o.substitutions).(*PTypeSubstitutionImpl);if !ok{return nil,false}
 if _,known:=sourceEmptyTypeSubstitutionFields(&sub.PTypeSubstitutionBase);!known{return nil,false}
 if _,known:=sourceParserBracketsFields(x);!known{return nil,false}
 if tuple!=nil{if _,known:=sourcePDelimitedFields(tuple);!known{return nil,false}}else if !sourcePNodeOwned(token){return nil,false}
 if star{return o,token.Rs()==StarObj}
 if !sourcePDecreasesConditionKnown(o.condition)||o.condition.IsDefined()!=condition.IsDefined(){return nil,false}
 if o.condition.IsDefined(){v:=o.condition.Get();native:=condition.Get();if v.keyword!=native.F1||v.exp!=native.F2{return nil,false}}
 return o,true
}
func sourcePDecreasesSubs(x PDecreasesClause)(sourcewriterlist.List[PTypeSubstitution],bool){
 o,known:=sourcePDecreasesFields(x);if !known{return sourcewriterlist.List[PTypeSubstitution]{},false};return o.substitutions,true
}
