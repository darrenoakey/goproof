// Pinned Gobra Program.scala:65–76,91–129. Actual source private lazy
// transitive pair publication and typed collection readers. Legacy
// string-key and slice-only collection methods remain unselected until
// their actual source consumers migrate, never ordinary fallback.
package internal

import (
    "sync"
    "unicode/utf8"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/theory"
)

// The source lazy value is one successful pair, not independent result
// maps. Its constructor-owned pointer remains the same across existing
// native value copies of LookupTable. No mutex is copied. The actual body
// only reads its own immutable direct maps and
// local variables, Type/Proxy products and pure collection operations;
// no path calls this table's transitive reader recursively. The mutex
// therefore models the source successful publication/serialization
// boundary without a sync.Once failed-execution tombstone.
type scopedLookupTransitiveCache struct{
    mu sync.Mutex
    pair *scopedLookupTransitivePair
}
func (l *LookupTable) scopedTransitivePair()scopedLookupTransitivePair{
    if l==nil||l.scopedSource==nil{panic(ScopedLookupTableUnavailable{Stage:"transitive source owner"})}
    state:=l.scopedTransitive
    if state==nil{panic(ScopedLookupTableUnavailable{Stage:"transitive source cache owner"})}
    state.mu.Lock()
    defer state.mu.Unlock()
    if state.pair!=nil{return *state.pair}
    result,ok:=computeScopedLookupTransitive(*l.scopedSource)
    if !ok{panic(ScopedLookupTableUnavailable{Stage:"source transitive lazy body"})}
    // Publish only the actual complete successful pair once. Source
    // failure leaves the lazy val uninitialized; defer unlock permits
    // a later source invocation rather than caching a failed result.
    state.pair=&result
    return result
}

// Actual typed source getImplementations and getMembers. The bool says
// whether this is a source table, never whether a source computation
// failed; technical source failure panics and cannot select ordinary.
func (l *LookupTable) ScopedSourceImplementations()(SourceInterfaceImplementationsMap,bool){
    if l==nil||l.scopedSource==nil{return SourceInterfaceImplementationsMap{},false}
    return l.scopedTransitivePair().implementations,true
}
func (l *LookupTable) ScopedSourceMembers()(SourceMemberProxiesMap,bool){
    if l==nil||l.scopedSource==nil{return SourceMemberProxiesMap{},false}
    return l.scopedTransitivePair().memberProxies,true
}

// Actual getImplementations.getOrElse(t.withAddressability(Exclusive),
// SortedSet.empty). Force the source lazy getter before key conversion;
// source absence constructs its own fresh default Ordering/TreeSet.
func (l *LookupTable) ScopedSourceLookupImplementations(t *InterfaceT)(scalasorted.Set[Type],bool){
    m,selected:=l.ScopedSourceImplementations()
    if !selected{return scalasorted.Set[Type]{},false}
    v,ok:=m.GetOrElse(t.WithAddressability(theory.Exclusive).(*InterfaceT),scopedEmptySourceTypeSortedSet)
    if !ok{panic(ScopedLookupTableUnavailable{Stage:"source lookupImplementations"})}
    return v,true
}
func (l *LookupTable) ScopedSourceLookupMembers(t Type)(scalasorted.Set[MemberProxy],bool){
    m,selected:=l.ScopedSourceMembers()
    if !selected{return scalasorted.Set[MemberProxy]{},false}
    v,ok:=m.GetOrElse(t.WithAddressability(theory.Exclusive),func()(scalasorted.Set[MemberProxy],bool){
        return scopedSourceMemberProxySet(nil)
    })
    if !ok{panic(ScopedLookupTableUnavailable{Stage:"source lookupMembers"})}
    return v,true
}

// Actual lookupMembers(t).find(_.name == name) on the retained SortedSet
// iterator. Source invalid native strings are only refused when equality
// is demanded, never preempt an empty source find.
func (l *LookupTable) scopedSourceLookupMember(t Type,name string)(MemberProxy,bool){
    members,selected:=l.ScopedSourceLookupMembers(t)
    if !selected{panic(ScopedLookupTableUnavailable{Stage:"source lookupMember mode"})}
    var found MemberProxy
    known:=true
    complete:=members.Each(func(p MemberProxy)bool{
        actual:=p.GetName()
        if !utf8.ValidString(actual)||!utf8.ValidString(name){known=false;return false}
        if actual==name{found=p;return false}
        return true
    })
    if !known||(!complete&&found==nil){panic(ScopedLookupTableUnavailable{Stage:"source lookupMember.find"})}
    return found,found!=nil
}

// Original Option.collect[MPredicateProxy] then by-name orElse alias
// Map.get on the ORIGINAL impl/itf/name tuple, without normalizing its
// addressability or reconstructing a rendered key.
func (l *LookupTable) scopedSourceLookupImplementationPredicate(impl Type,itf *InterfaceT,name string)(PredicateProxy,bool){
    if m,found:=l.scopedSourceLookupMember(impl,name);found{
        if p,ok:=m.(*MPredicateProxy);ok{return p,true}
    }
    key:=NewScopedSourceProofAliasKey(impl,itf,name)
    p,found,known:=l.scopedSource.ProofAliases.Get(key)
    if !known{panic(ScopedLookupTableUnavailable{Stage:"source lookupImplementationPredicate alias get"})}
    if !found{return nil,false}
    return p,true
}

// Original source lookupImplementations(t).filterNot(_.isInstanceOf[InterfaceT]).
// Actual TreeSet.filterNot is the inherited strict fresh mutable builder
// path, not its distinct RB.filterEntries filter override. Keep the
// source ordering object and fresh result even if every key is retained.
func (l *LookupTable) ScopedSourceLookupNonInterfaceImplementations(t *InterfaceT)(scalasorted.Set[Type],bool){
    values,selected:=l.ScopedSourceLookupImplementations(t)
    if !selected{return scalasorted.Set[Type]{},false}
    filtered,ok:=scalasorted.FilterNot(values,func(value Type)(bool,bool){
        if _,known:=ScopedSourceInternalTypeSame(value,value);!known{return false,false}
        _,isInterface:=value.(*InterfaceT)
        return isInterface,true
    })
    if !ok{panic(ScopedLookupTableUnavailable{Stage:"source lookupNonInterfaceImplementations.filterNot"})}
    return filtered,true
}
