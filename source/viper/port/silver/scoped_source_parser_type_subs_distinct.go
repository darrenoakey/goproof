// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala627–642 actual selected expression substitution
// Seq receiver family, sizeIs, distinct/zipWithIndex/filter/map.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceParserSubSeq struct{
    list sourcewriterlist.List[PTypeSubstitution]
    deque *sourceParserDeque[PTypeSubstitution]
}
func(s sourceParserSubSeq)known()bool{return (s.list.Known()&&s.deque==nil)||(!s.list.Known()&&s.deque!=nil&&s.deque.known())}
func(s sourceParserSubSeq)length()int{if s.list.Known(){return s.list.Len()};return s.deque.length()}
func(s sourceParserSubSeq)empty()bool{if s.list.Known(){return s.list.IsEmpty()};return s.deque.length()==0}
func(s sourceParserSubSeq)atMostOne()bool{if s.list.Known(){return sourcewriterlist.SizeAtMostOne(s.list)};return s.deque.length()<=1}
func(s sourceParserSubSeq)head()(PTypeSubstitution,bool){
    if !s.known()||s.empty(){return nil,false}
    if s.list.Known(){return sourcewriterlist.Head(s.list),true}
    return s.deque.at(0),true
}
func(s sourceParserSubSeq)toList()(sourcewriterlist.List[PTypeSubstitution],bool){
    if !s.known(){return sourcewriterlist.List[PTypeSubstitution]{},false}
    if s.list.Known(){return s.list,true}
    return s.deque.toList()
}
func(s sourceParserSubSeq)toSeq()(sourcewriterlist.List[PTypeSubstitution],bool){
    // immutable.Seq.from delegates List, immutable List retained.
    return s.toList()
}
func sourceParserExpressionSubSeq(e PExp)(sourceParserSubSeq,bool){
    var no sourceParserSubSeq
    if !sourcePNodeOwned(e){return no,false}
    if a,ok:=e.(*PAnnotatedExp);ok{return sourceParserExpressionSubSeq(a.E())}
    if x,ok:=e.(*PLet);ok{v,k:=sourcePLetSubstitutions(x);return sourceParserSubSeq{list:v},k}
    if x,ok:=e.(*PPredicateInstance);ok{o,k:=sourcePPredicateInstanceFields(x);if !k{return no,false};return sourceParserSubSeq{deque:o.deque},true}
    if q,ok:=e.(PQuantifier);ok{
        list,known:=sourceParserBinderSubs(q);return sourceParserSubSeq{list:list},known
    }
    if op,ok:=e.(POpApp);ok{
        o,known:=sourceParserOpDequeFields(op);if !known{return no,false}
        return sourceParserSubSeq{deque:o.deque},true
    }
    list,known:=sourceLiteralSubstitutions(e)
    return sourceParserSubSeq{list:list},known
}
func(s sourceParserSubSeq)flatMapOption(f func(PTypeSubstitution)(sourceoption.Option[PTypeSubstitution],bool))(sourceParserSubSeq,bool){
    var no sourceParserSubSeq
    if !s.known()||f==nil{return no,false}
    if s.list.Known(){
        result,known:=sourcewriterlist.FlatMapOption(s.list,func(p PTypeSubstitution)sourceoption.Option[PTypeSubstitution]{
            value,known:=f(p);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source substitution List.flatMap"})};return value
        })
        return sourceParserSubSeq{list:result},known
    }
    out:=sourceNewParserDeque[PTypeSubstitution]()
    for i:=0;i<s.deque.length();i++{
        value,known:=f(s.deque.at(i));if !known||!value.Known(){return no,false}
        if !value.IsEmpty()&&!out.append(value.Get()){return no,false}
    }
    return sourceParserSubSeq{deque:out},true
}
func sourceParserDistinctDeque(q *sourceParserDeque[PTypeSubstitution])(*sourceParserDeque[PTypeSubstitution],bool){
    if !q.known(){return nil,false}
    // Original newSpecificBuilder before mutable HashSet.
    out:=sourceNewParserDeque[PTypeSubstitution]()
    ops,known:=scalachamp.NewOps(sourceParserSubProductHash,sourceParserSubProductEqual,func(a,b PTypeSubstitution)(bool,bool){
        aa,k:=sourceParserSubProductOf(a);if !k{return false,false}
        bb,k:=sourceParserSubProductOf(b);if !k{return false,false}
        return aa.self==bb.self,true
    });if !known{return nil,false}
    seen,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return nil,false}
    for i:=0;i<q.length();i++{
        next:=q.at(i)
        keep,known:=seen.Add(next);if !known{return nil,false}
        if keep&&!out.append(next){return nil,false}
    }
    return out,true
}
type sourceParserIndexedSub struct{sub PTypeSubstitution;i int32}
func sourceParserSubsumes(sub,sup PTypeSubstitution)(bool,bool){
    a,known:=sourceParserSubProductOf(sub);if !known{return false,false}
    b,known:=sourceParserSubProductOf(sup);if !known{return false,false}
    if a.positive==nil{return true,true}
    result,known:=true,true
    a.positive.source.Each(func(e scalachamp.MapEntry[string,PType])bool{
        pair:=&sourceParserSubBinding{e.Key,e.Value}
        if b.positive==nil{result=false;return false}
        // Actual sup.m.contains(name) before independent apply.
        found,k:=b.positive.source.Contains(pair.key);if !k{known=false;return false}
        if !found{result=false;return false}
        value,found,k:=b.positive.source.Get(pair.key);if !k||!found{known=false;return false}
        common,k:=sourceParserSelectedCommon(value,pair.value,true);if !k{known=false;return false}
        if common.IsEmpty(){result=false;return false}
        equal,k:=sourceParserSelectedTypeEqual(common.Get(),pair.value);if !k{known=false;return false}
        result=equal;return equal
    })
    return result,known
}
func sourceParserDistinctPairKeep(sub,sup *sourceParserIndexedSub)(bool,bool){
    if sub==nil||sup==nil{return false,false}
    if sub.i==sup.i{return true,true}
    includes,known:=sourceParserSubsumes(sub.sub,sup.sub)
    return !includes,known
}
func sourceParserTypeSubsDistinct(e PExp)(sourceParserSubSeq,bool){
    var no sourceParserSubSeq
    substitutions,known:=sourceParserExpressionSubSeq(e);if !known{return no,false}
    if substitutions.atMostOne(){
        // Original sizeIs <= 1 then .toList (same List or new
        // immutable List copied from actual mutable deque).
        list,known:=substitutions.toList();return sourceParserSubSeq{list:list},known
    }
    if substitutions.list.Known(){
        distinct,known:=sourceParserDistinctSubstitutions(substitutions.list);if !known{return no,false}
        var index int32
        all:=sourcewriterlist.Map(distinct,func(s PTypeSubstitution)*sourceParserIndexedSub{
            pair:=&sourceParserIndexedSub{s,index};index++;return pair
        })
        filtered,known:=sourcewriterlist.FilterQualified(all,func(sub *sourceParserIndexedSub)(bool,bool){
            k:=true
            keep:=sourcewriterlist.Forall(all,func(sup *sourceParserIndexedSub)bool{
                ok,known:=sourceParserDistinctPairKeep(sub,sup);k=known;return known&&ok
            });return keep,k
        });if !known{return no,false}
        result:=sourcewriterlist.Map(filtered,func(p *sourceParserIndexedSub)PTypeSubstitution{return p.sub})
        return sourceParserSubSeq{list:result},true
    }
    distinct,known:=sourceParserDistinctDeque(substitutions.deque);if !known{return no,false}
    var index int32
    all,known:=sourceParserDequeMap(distinct,func(s PTypeSubstitution)(*sourceParserIndexedSub,bool){
        pair:=&sourceParserIndexedSub{s,index};index++;return pair,true
    });if !known{return no,false}
    filtered,known:=sourceParserDequeFilter(all,func(sub *sourceParserIndexedSub)(bool,bool){
        for i:=0;i<all.length();i++{
            keep,known:=sourceParserDistinctPairKeep(sub,all.at(i));if !known||!keep{return keep,known}
        }
        return true,true
    });if !known{return no,false}
    result,known:=sourceParserDequeMap(filtered,func(p *sourceParserIndexedSub)(PTypeSubstitution,bool){return p.sub,true})
    return sourceParserSubSeq{deque:result},known
}
