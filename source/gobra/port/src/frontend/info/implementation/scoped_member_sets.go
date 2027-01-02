// Source: resolution/MemberResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06 (MPL-2.0; Copyright (c) 2011-2020 ETH Zurich).
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
)

type scopedEmbeddedContext interface {
	MiscTypeIn(*sourcebase.AttributeScope, ast.PMisc) st.Type
	CreateEmbbedIn(*sourcebase.AttributeScope, *ast.PEmbeddedDecl) *st.Embbed
}

// The DomainFunction owner uses the same source collection factory and
// path operations as the other prepared member families. Its typed domain
// is attached once from the actual generation before publication.
type preparedDomainCollections struct {
    domain func()*resolution.PreparedMemberNameDomain[*st.DomainFunction]
}
func requirePreparedDomainSet(set *resolution.PreparedAdvancedMemberSet[*st.DomainFunction],known bool) *resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
    if !known||set==nil { panic(scopedReceiverCollectionUnavailable{stage:"prepared domain function set"}) }
    return set
}
func preparedDomainAdmitted(m *st.DomainFunction) bool {
    _,ok:=scalaDomainFunctionDescribe(m)
    return ok
}
func (c preparedDomainCollections) init(members []*st.DomainFunction) *resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
    return requirePreparedDomainSet(resolution.PrepareAdvancedMemberSet(c.domain(),members,preparedDomainAdmitted,
        func([]resolution.MemberNameReference,[]resolution.MemberNameReference)(bool,bool){return false,false},
        func(a,b *st.DomainFunction)(bool,bool){return a==b,true},scalaDomainFunctionHash,scalaDomainFunctionEqual))
}
func (c preparedDomainCollections) empty() *resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
    return requirePreparedDomainSet(resolution.PrepareEmptyAdvancedMemberSet(c.domain()))
}
func (c preparedDomainCollections) union(left,right *resolution.PreparedAdvancedMemberSet[*st.DomainFunction]) *resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
    return requirePreparedDomainSet(resolution.PrepareAdvancedMemberSetUnion(left,right,preparedDomainAdmitted,scalaDomainFunctionHash,scalaDomainFunctionEqual,
        preparedEmbeddedAdmitted,
        func(e *st.Embbed)(uint32,bool){return scalaStructMemberHash(e)},
        func(a,b *st.Embbed)(bool,bool){return scalaStructMemberEqual(a,b)}))
}
func (c preparedDomainCollections) suffix(_ *sourcebase.AttributeScope,t st.Type) *resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
    if domain,ok:=t.(*st.DomainT);ok {
        decl:=domain.Decl()
        members:=make([]*st.DomainFunction,0,decl.Funcs.Len())
        for _,f:=range decl.Funcs.Values() { members=append(members,st.NewScopedSourceDomainFunction(f,decl,domain.Context())) }
        return c.init(members)
    }
    return c.empty()
}

// MemberResolution.scala makePastPromotions and domainFunctionSet. The two
// actual attributes are retained on the existing member lookup owner. No
// linear map, cache duplicate or fallback; typed failure does not memoize
// unknown as an empty source collection.
func (m *scopedMemberLookup) newPreparedDomainFunctions() *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[*st.DomainFunction]] {
    c:=preparedDomainCollections{domain:func()*resolution.PreparedMemberNameDomain[*st.DomainFunction]{return m.preparedDomainNameDomain}}
    node:=func(t st.Type)*sourcebase.AttributeNode{return t.AttributeNode()}
    promoted:=&sourcebase.ScopedParamAttribute[bool,st.Type,*resolution.PreparedAdvancedMemberSet[*st.DomainFunction],bool]{
        Name:"pastPromotedDomainFunctions",Node:node,Normalize:func(b bool)bool{return b},
    }
    promoted.Compute=func(s *sourcebase.AttributeScope,past bool,t st.Type)*resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
        switch x:=t.(type) {
        case *st.DeclaredT:
            ctx:=x.Context().(scopedSymbolContext)
            return requirePreparedDomainSet(promoted.ApplyIn(s,past,ctx.SymbTypeIn(s,typeDeclRHS(x.Decl()))).PrepareSurface())
        case st.PointerT:
            if !past {return requirePreparedDomainSet(promoted.ApplyIn(s,true,x.Elem()).PrepareRef())}
        case *st.StructT:
            items:=x.Decl().Embedded().Values()
            sets:=make([]*resolution.PreparedAdvancedMemberSet[*st.DomainFunction],0,len(items))
            for _,e:=range items {
                ctx:=x.Context().(scopedEmbeddedContext)
                et:=ctx.MiscTypeIn(s,e.Typ)
                all:=c.union(c.suffix(s,et),promoted.ApplyIn(s,false,et))
                sets=append(sets,requirePreparedDomainSet(all.PreparePromote(ctx.CreateEmbbedIn(s,e),preparedEmbeddedAdmitted)))
            }
            if len(sets)==0 {return c.empty()}
            result:=sets[0]
            for _,set:=range sets[1:] {result=c.union(result,set)}
            return result
        case *st.InterfaceT:
            if !past {return c.suffix(s,x)}
        }
        return c.empty()
    }
    return &sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[*st.DomainFunction]]{
        Name:"domainFunctionSet",Node:node,Compute:func(s *sourcebase.AttributeScope,t st.Type)*resolution.PreparedAdvancedMemberSet[*st.DomainFunction] {
            if single,ok:=st.Single.Unapply(t);ok {return c.union(c.suffix(s,single),promoted.ApplyIn(s,false,single))}
            return c.empty()
        },
    }
}
