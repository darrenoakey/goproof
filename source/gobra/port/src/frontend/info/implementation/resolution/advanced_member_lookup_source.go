// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra AdvancedMemberSet.scala lookup/lookupWithPath/containsAll.
// Dormant typed native member collection query, no ordinary map conversion.
package resolution

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

// Lookup queries the real prepared immutable Map in its actual key domain.
// No incoming query name is inserted, and String reference identity is
// never inferred for a value-only lookup. found and known remain distinct.
func (s *PreparedAdvancedMemberSet[M]) prepareLookupRecord(name string) (*Record[M],bool,bool) {
    if s==nil||!s.UsesMemberNameDomain(s.domain){return nil,false,false}
    key,ok:=lookupMemberName(name)
    if !ok{return nil,false,false}
    r,found,known:=s.internal.Get(key)
    if !known||found&&(r==nil||!r.sourceRecordKnown()){return nil,false,false}
    return r,found,true
}

// Source lookup result is the actual immutable tuple containing the
// retained path, not a path slice or reconstructed identity. The member
// is erased to the source upper bound; the original occurrence is retained.
type SourceMemberPathPair struct{
    member st.Entity
    path sourceMemberPathVector
}
func (p *SourceMemberPathPair) Member()st.Entity{return p.member}
func (p *SourceMemberPathPair) PathView()(SourceMemberPathView,bool){
    if p==nil||!p.path.known(){return SourceMemberPathView{},false}
    return SourceMemberPathView{path:p.path},true
}
func (p *SourceMemberPathPair) PathValues()[]MemberPath{
    if p==nil||!p.path.known(){panic("unqualified source member path")}
    return p.path.values()
}
// Actual MemberResolution.tryPackageLookup flatMap callback: no
// reconstruction for None; fresh tuple and Some only after externalRegular.
func SourcePackageLookupPair(o ast.SourceAstOption[st.Regular])ast.SourceAstOption[*SourceMemberPathPair]{
    if o.IsEmpty(){return ast.NewSourceAstNone[*SourceMemberPathPair]()}
    member:=o.Get()
    return ast.NewSourceAstSome(&SourceMemberPathPair{member:member,path:sourceMemberPathEmpty()})
}
// The three actual tryDotLookup diagnostic branches construct a fresh
// ErrorMsgEntity, empty Vector, Tuple2 and Some in this order.
func SourceDotErrorPair(e *st.ErrorMsgEntity)ast.SourceAstOption[*SourceMemberPathPair]{
    if e==nil{panic("unqualified source member error")}
    return ast.NewSourceAstSome(&SourceMemberPathPair{member:e,path:sourceMemberPathEmpty()})
}
func (s *PreparedAdvancedMemberSet[M]) prepareSourceRecordOption(name string)(ast.SourceAstOption[*Record[M]],bool){
    r,found,known:=s.prepareLookupRecord(name)
    if !known{return ast.SourceAstOption[*Record[M]]{},false}
    if !found{return ast.NewSourceAstNone[*Record[M]](),true}
    return ast.NewSourceAstSome(r),true
}
func (s *PreparedAdvancedMemberSet[M]) PrepareLookupSource(name string)(ast.SourceAstOption[M],bool){
    o,known:=s.prepareSourceRecordOption(name)
    if !known{return ast.SourceAstOption[M]{},false}
    if o.IsEmpty(){return ast.NewSourceAstNone[M](),true}
    return ast.NewSourceAstSome(o.Get().Member),true
}
func (s *PreparedAdvancedMemberSet[M]) PrepareLookupWithSourcePath(name string)(ast.SourceAstOption[*SourceMemberPathPair],bool){
    o,known:=s.prepareSourceRecordOption(name)
    if !known{return ast.SourceAstOption[*SourceMemberPathPair]{},false}
    if o.IsEmpty(){return ast.NewSourceAstNone[*SourceMemberPathPair](),true}
    r:=o.Get()
    pair:=&SourceMemberPathPair{member:r.Member,path:r.sourceRecord.path}
    return ast.NewSourceAstSome(pair),true
}

// Existing native callers project only after actual source Option.map.
func (s *PreparedAdvancedMemberSet[M]) PrepareLookup(name string)(M,bool,bool){
    var zero M
    o,known:=s.PrepareLookupSource(name)
    if !known{return zero,false,false}
    if o.IsEmpty(){return zero,false,true}
    return o.Get(),true,true
}
func (s *PreparedAdvancedMemberSet[M]) PrepareLookupWithPath(name string)(M,[]MemberPath,bool,bool){
    var zero M
    o,known:=s.PrepareLookupWithSourcePath(name)
    if !known{return zero,nil,false,false}
    if o.IsEmpty(){return zero,nil,false,true}
    p:=o.Get()
    member,ok:=p.Member().(M);if !ok{return zero,nil,false,false}
    return member,p.PathValues(),true,true
}

// Original other.internal.keySet.forall(internal.contains) consumes actual
// key iterator order and short-circuits the first false or unknown query.
// It does not substitute lookup/get for source contains' raw-hash guard.
func (s *PreparedAdvancedMemberSet[M]) PrepareContainsAll(other *PreparedAdvancedMemberSet[M]) (bool,bool) {
    if s==nil||!s.UsesMemberNameDomain(s.domain)||!other.UsesMemberNameDomain(s.domain){return false,false}
    result,known:=true,true
    complete:=other.internal.Each(func(entry scalachamp.MapEntry[MemberNameReference,*Record[M]])bool{
        result,known=s.internal.Contains(entry.Key)
        return known&&result
    })
    if !complete{return false,known&& !result}
    return true,true
}

// PrepareEachMember exposes the actual internal Map's selected values in
// source iterator order. It serves collect/flatMap/exists consumers which
// ignore the MemberPath, without replacing the source callback by lookup
// of a name-only snapshot. False callback means ordinary early stopping;
// unknown collection/name/record remains separately reported.
func (s *PreparedAdvancedMemberSet[M]) PrepareEachMember(f func(string,M)bool) (bool,bool) {
    if s==nil||!s.UsesMemberNameDomain(s.domain)||f==nil{return false,false}
    known:=true
    completed:=s.internal.Each(func(entry scalachamp.MapEntry[MemberNameReference,*Record[M]])bool{
        name,ok:=entry.Key.Text()
        if !ok||entry.Value==nil{known=false;return false}
        return f(name,entry.Value.Member)
    })
    return completed,known
}

// Actual AdvancedMemberSet.forall/exists/map/flatMap callback argument
// constructs a fresh (member,path) tuple on each selected encounter. The
// source path Vector is retained, not projected. collect has a different
// callback signature and keeps its existing member-only traversal.
func(s *PreparedAdvancedMemberSet[M])PrepareEachSourceMemberPathPair(f func(string,*SourceMemberPathPair)bool)(bool,bool){
    if s==nil||!s.UsesMemberNameDomain(s.domain)||f==nil{return false,false}
    known:=true
    completed:=s.internal.Each(func(entry scalachamp.MapEntry[MemberNameReference,*Record[M]])bool{
        name,ok:=entry.Key.Text()
        r:=entry.Value
        if !ok||r==nil||!r.sourceRecordKnown(){known=false;return false}
        return f(name,&SourceMemberPathPair{member:r.Member,path:r.sourceRecord.path})
    })
    return completed,known
}
func(s *PreparedAdvancedMemberSet[M])PrepareSourceExists(f func(string,*SourceMemberPathPair)bool)(bool,bool){
    if f==nil{return false,false}
    found:=false
    completed,known:=s.PrepareEachSourceMemberPathPair(func(n string,p *SourceMemberPathPair)bool{
        found=f(n,p)
        return !found
    })
    if !known||!completed&&!found{return false,false}
    return found,true
}
