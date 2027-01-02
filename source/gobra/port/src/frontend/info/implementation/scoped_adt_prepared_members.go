// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source MemberResolution.scala:84-129,252-271; AdvancedMemberSet.scala errors.
// Pinned baa53cceb32035d0edf36bad9f132a92a16d8d06. Dormant concrete ADT
// member and constructor owner; domain-function collections remain separate.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
)

func preparedAdtMemberReference(m st.TypeMember) (any,bool) {
    switch x:=m.(type){
    case *st.AdtClause:return x,x!=nil
    case *st.AdtDestructor:return x,x!=nil
    case *st.AdtDiscriminator:return x,x!=nil
    }
    return nil,false
}

// The same exact source collection operations are instantiated for the
// two actual ADT carriers; no widening/conversion to the method set.
type preparedAdtCollections[M st.TypeMember] struct {
    domain func()*resolution.PreparedMemberNameDomain[M]
}
func requirePreparedAdtSet[M st.TypeMember](s *resolution.PreparedAdvancedMemberSet[M],known bool) *resolution.PreparedAdvancedMemberSet[M] {
    if !known||s==nil{panic(scopedReceiverCollectionUnavailable{stage:"prepared ADT member/constructor set"})}
    return s
}
func (c preparedAdtCollections[M]) admit(m M) bool {
    _,ok:=scalaAdtMemberDescribe(m)
    return ok
}
func (c preparedAdtCollections[M]) hash(m M) (uint32,bool) {return scalaAdtMemberHash(m)}
func (c preparedAdtCollections[M]) equal(a,b M) (bool,bool) {return scalaAdtMemberEqual(a,b)}
func (c preparedAdtCollections[M]) same(a,b M) (bool,bool) {
    l,lok:=preparedAdtMemberReference(a);r,rok:=preparedAdtMemberReference(b)
    if !lok||!rok{return false,false}
    return l==r,true
}
func (c preparedAdtCollections[M]) init(members []M) *resolution.PreparedAdvancedMemberSet[M] {
    return requirePreparedAdtSet(resolution.PrepareAdvancedMemberSet(c.domain(),members,c.admit,
        func([]resolution.MemberNameReference,[]resolution.MemberNameReference)(bool,bool){return false,false},
        c.same,c.hash,c.equal))
}
func (c preparedAdtCollections[M]) empty() *resolution.PreparedAdvancedMemberSet[M] {
    return requirePreparedAdtSet(resolution.PrepareEmptyAdvancedMemberSet(c.domain()))
}
func (c preparedAdtCollections[M]) union(left,right *resolution.PreparedAdvancedMemberSet[M]) *resolution.PreparedAdvancedMemberSet[M] {
    return requirePreparedAdtSet(resolution.PrepareAdvancedMemberSetUnion(left,right,c.admit,c.hash,c.equal,
        preparedEmbeddedAdmitted,
        func(e *st.Embbed)(uint32,bool){return scalaStructMemberHash(e)},
        func(a,b *st.Embbed)(bool,bool){return scalaStructMemberEqual(a,b)}))
}
func (c preparedAdtCollections[M]) unionVector(sets []*resolution.PreparedAdvancedMemberSet[M]) *resolution.PreparedAdvancedMemberSet[M] {
    if len(sets)==0{return c.empty()}
    result:=sets[0]
    for _,set:=range sets[1:]{result=c.union(result,set)}
    return result
}

// Actual makePastPromotions for these prepared continuations. Source
// paramAttr key is (pastDeref, actual type occurrence); recursion reuses
// exactly this attribute and caller scope.
func (c preparedAdtCollections[M]) promotedSet(name,promotedName string,
    suffix sourcebase.ScopedEval[st.Type,*resolution.PreparedAdvancedMemberSet[M]],
) *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[M]] {
    node:=func(x st.Type)*sourcebase.AttributeNode{return x.AttributeNode()}
    promoted:=&sourcebase.ScopedParamAttribute[bool,st.Type,*resolution.PreparedAdvancedMemberSet[M],bool]{
        Name:promotedName,Node:node,Normalize:func(b bool)bool{return b},
    }
    promoted.Compute=func(s *sourcebase.AttributeScope,past bool,x st.Type) *resolution.PreparedAdvancedMemberSet[M]{
        switch typ:=x.(type){
        case *st.DeclaredT:
            ctx:=typ.Context().(scopedSymbolContext)
            return requirePreparedAdtSet(promoted.ApplyIn(s,past,ctx.SymbTypeIn(s,typeDeclRHS(typ.Decl()))).PrepareSurface())
        case st.PointerT:
            if !past{return requirePreparedAdtSet(promoted.ApplyIn(s,true,typ.Elem()).PrepareRef())}
        case *st.StructT:
            items:=typ.Decl().Embedded().Values()
            sets:=make([]*resolution.PreparedAdvancedMemberSet[M],0,len(items))
            for _,e:=range items{
                ctx:=typ.Context().(scopedEmbeddedContext)
                et:=ctx.MiscTypeIn(s,e.Typ)
                all:=c.union(suffix(s,et),promoted.ApplyIn(s,false,et))
                sets=append(sets,requirePreparedAdtSet(all.PreparePromote(ctx.CreateEmbbedIn(s,e),preparedEmbeddedAdmitted)))
            }
            return c.unionVector(sets)
        case *st.InterfaceT:
            if !past{return suffix(s,typ)}
        }
        return c.empty()
    }
    return &sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[M]]{
        Name:name,Node:node,Compute:func(s *sourcebase.AttributeScope,x st.Type)*resolution.PreparedAdvancedMemberSet[M]{
            if single,ok:=st.Single.Unapply(x);ok{
                return c.union(suffix(s,single),promoted.ApplyIn(s,false,single))
            }
            return c.empty()
        },
    }
}

func preparedAdtClauseMembers(c preparedAdtCollections[st.AdtMember],n *ast.PAdtClause,
    d *ast.PTypeDef,a *ast.PAdtType,ctx st.ContextualTypeContext,
) *resolution.PreparedAdvancedMemberSet[st.AdtMember] {
    // Original flatten/map creates all destructor objects before the
    // discriminator. The discriminator is then prepended to the vector.
    var flattened []*ast.PFieldDecl
    for _,group:=range n.Args.Values(){flattened=append(flattened,group.Fields.Values()...)}
    fields:=make([]st.AdtMember,0,len(flattened))
    for _,f:=range flattened{fields=append(fields,st.NewAdtDestructor(f,d,a,ctx))}
    discriminator:=st.NewAdtDiscriminator(n,d,a,ctx)
    return c.init(append([]st.AdtMember{discriminator},fields...))
}
func (t *scopedDataMemberSets) newPreparedAdtMembers() *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[st.AdtMember]] {
    c:=preparedAdtCollections[st.AdtMember]{domain:func()*resolution.PreparedMemberNameDomain[st.AdtMember]{return t.preparedAdtNameDomain}}
    node:=func(x st.Type)*sourcebase.AttributeNode{return x.AttributeNode()}
    suffix:=&sourcebase.ScopedParamAttribute[bool,st.Type,*resolution.PreparedAdvancedMemberSet[st.AdtMember],bool]{
        Name:"adtSuffix",Node:node,Normalize:func(b bool)bool{return b},
    }
    suffix.Compute=func(s *sourcebase.AttributeScope,past bool,x st.Type)*resolution.PreparedAdvancedMemberSet[st.AdtMember]{
        switch typ:=x.(type){
        case *st.DeclaredT:
            return requirePreparedAdtSet(suffix.ApplyIn(s,past,typ.Context().(scopedSymbolContext).SymbTypeIn(s,typeDeclRHS(typ.Decl()))).PrepareSurface())
        case st.PointerT:
            if !past{return requirePreparedAdtSet(suffix.ApplyIn(s,true,typ.Elem()).PrepareRef())}
        case *st.AdtT:
            a:=typ.AdtDecl()
            sets:=make([]*resolution.PreparedAdvancedMemberSet[st.AdtMember],0,a.Clauses.Len())
            for _,clause:=range a.Clauses.Values(){
                sets=append(sets,preparedAdtClauseMembers(c,clause,typ.Decl(),a,typ.Context()))
            }
            return c.unionVector(sets)
        case *st.AdtClauseT:
            return preparedAdtClauseMembers(c,typ.Decl(),typ.TypeDecl(),typ.AdtDecl(),typ.Context())
        }
        return c.empty()
    }
    return c.promotedSet("adtMemberSet","pastPromotedAdtMembers",func(s *sourcebase.AttributeScope,x st.Type)*resolution.PreparedAdvancedMemberSet[st.AdtMember]{
        return suffix.ApplyIn(s,false,x)
    })
}

func (t *scopedDataMemberSets) newPreparedAdtConstructors() *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[*st.AdtClause]] {
    c:=preparedAdtCollections[*st.AdtClause]{domain:func()*resolution.PreparedMemberNameDomain[*st.AdtClause]{return t.preparedAdtConstructorNameDomain}}
    // Unlike adtSuffix, constructorSuffix is the direct AdtT case only.
    return c.promotedSet("adtConstructorSet","pastPromotedAdtConstructors",func(_ *sourcebase.AttributeScope,x st.Type)*resolution.PreparedAdvancedMemberSet[*st.AdtClause]{
        if typ,ok:=x.(*st.AdtT);ok{
            clauses:=typ.AdtDecl().Clauses.Values()
            members:=make([]*st.AdtClause,0,len(clauses))
            for _,clause:=range clauses{members=append(members,st.NewAdtClause(clause,typ.Decl(),typ.Context()))}
            return c.init(members)
        }
        return c.empty()
    })
}

func preparedAdtDuplicateErrors[M st.TypeMember](set *resolution.PreparedAdvancedMemberSet[M],n *ast.PAdtType) []sourcebase.Message {
    out,known:=set.PrepareDuplicateMessages(n,func()(uint32,string,bool){return preparedDuplicateSubject(n)})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"prepared ADT duplicate diagnostics"})}
    return out
}
