// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: MemberResolution.scala:58-79,252-271, pinned
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant real struct-member suffix/ordered promotion migration.
package implementation

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
)

type scopedPreparedStructSet = *resolution.PreparedAdvancedMemberSet[st.StructMember]

func requirePreparedStructSet(set scopedPreparedStructSet,known bool) scopedPreparedStructSet {
    if !known||set==nil{panic(scopedReceiverCollectionUnavailable{stage:"prepared struct fields"})}
    return set
}

func preparedStructMemberAdmitted(m st.StructMember) bool {
    _,ok:=scalaStructMemberDescribe(m)
    return ok
}

// Field and Embbed are the actual boxed native representatives of the
// source member values. Structural descriptor equality remains separate
// from the reference comparison used by the source collection factories.
func preparedStructMemberReference(m st.StructMember) (any,bool) {
    switch x:=m.(type) {
    case *st.Field:return x,x!=nil
    case *st.Embbed:return x,x!=nil
    }
    return nil,false
}
func preparedStructMemberSame(a,b st.StructMember) (bool,bool) {
    l,lok:=preparedStructMemberReference(a);r,rok:=preparedStructMemberReference(b)
    if !lok||!rok{return false,false}
    return l==r,true
}
func preparedEmbeddedAdmitted(e *st.Embbed) bool {
    _,ok:=scalaStructMemberDescribe(e)
    return ok
}
func (t *scopedDataMemberSets) prepareStructSet(members []st.StructMember) scopedPreparedStructSet {
    return requirePreparedStructSet(resolution.PrepareAdvancedMemberSet(t.preparedStructNameDomain,members,
        preparedStructMemberAdmitted,
        func([]resolution.MemberNameReference,[]resolution.MemberNameReference)(bool,bool){return false,false},
        preparedStructMemberSame,
        func(m st.StructMember)(uint32,bool){return scalaStructMemberHash(m)},
        func(a,b st.StructMember)(bool,bool){return scalaStructMemberEqual(a,b)}))
}
func (t *scopedDataMemberSets) emptyPreparedStructSet() scopedPreparedStructSet {
    return requirePreparedStructSet(resolution.PrepareEmptyAdvancedMemberSet(t.preparedStructNameDomain))
}
func unionPreparedStructSets(left,right scopedPreparedStructSet) scopedPreparedStructSet {
    return requirePreparedStructSet(resolution.PrepareAdvancedMemberSetUnion(left,right,
        preparedStructMemberAdmitted,
        func(m st.StructMember)(uint32,bool){return scalaStructMemberHash(m)},
        func(a,b st.StructMember)(bool,bool){return scalaStructMemberEqual(a,b)},
        preparedEmbeddedAdmitted,
        func(e *st.Embbed)(uint32,bool){return scalaStructMemberHash(e)},
        func(a,b *st.Embbed)(bool,bool){return scalaStructMemberEqual(a,b)}))
}
func (t *scopedDataMemberSets) unionPreparedStructVector(sets []scopedPreparedStructSet) scopedPreparedStructSet {
    if len(sets)==0{return t.emptyPreparedStructSet()}
    result:=sets[0]
    for _,set:=range sets[1:]{result=unionPreparedStructSets(result,set)}
    return result
}

// The source evaluates both constructor field lists before their
// entity-producing maps; fields' complete init precedes embedded init.
func (t *scopedDataMemberSets) directPreparedFields(s *sourcebase.AttributeScope,x *st.StructT) scopedPreparedStructSet {
    es,fs:=x.Decl().Embedded(),x.Decl().Fields()
    ctx:=t.def
    if x.Context()!=t.local {ctx=x.Context().(scopedStructDefContext)}
    fields:=make([]st.StructMember,0,fs.Len())
    for _,f:=range fs.Values(){fields=append(fields,ctx.CreateFieldIn(s,f))}
    first:=t.prepareStructSet(fields)
    embeds:=make([]st.StructMember,0,es.Len())
    for _,e:=range es.Values(){embeds=append(embeds,ctx.CreateEmbbedIn(s,e))}
    return unionPreparedStructSets(first,t.prepareStructSet(embeds))
}

// Replace the one struct continuation's actual two paramAttrs and outer
// attr. Other existing member families retain their separate continuations.
// Scope, owner identities and parameter/type attribution cells are the
// original ones. No second field cache, ordinary map fallback or output
// projection is retained.
func (t *scopedDataMemberSets) newPreparedStructFields() *sourcebase.ScopedCachedAttribute[st.Type,scopedPreparedStructSet] {
    node:=func(x st.Type)*sourcebase.AttributeNode{return x.AttributeNode()}
    suffix:=&sourcebase.ScopedParamAttribute[bool,st.Type,scopedPreparedStructSet,bool]{
        Name:"fieldSuffix",Node:node,Normalize:func(b bool)bool{return b},
    }
    suffix.Compute=func(s *sourcebase.AttributeScope,past bool,x st.Type) scopedPreparedStructSet {
        switch typ:=x.(type){
        case *st.DeclaredT:
            ctx:=typ.Context().(scopedSymbolContext)
            return requirePreparedStructSet(suffix.ApplyIn(s,past,ctx.SymbTypeIn(s,typeDeclRHS(typ.Decl()))).PrepareSurface())
        case st.PointerT:
            if !past{return requirePreparedStructSet(suffix.ApplyIn(s,true,typ.Elem()).PrepareRef())}
        case *st.StructT:
            return t.directPreparedFields(s,typ)
        }
        return t.emptyPreparedStructSet()
    }
    promoted:=&sourcebase.ScopedParamAttribute[bool,st.Type,scopedPreparedStructSet,bool]{
        Name:"pastPromotedFields",Node:node,Normalize:func(b bool)bool{return b},
    }
    promoted.Compute=func(s *sourcebase.AttributeScope,past bool,x st.Type) scopedPreparedStructSet {
        switch typ:=x.(type){
        case *st.DeclaredT:
            ctx:=typ.Context().(scopedSymbolContext)
            return requirePreparedStructSet(promoted.ApplyIn(s,past,ctx.SymbTypeIn(s,typeDeclRHS(typ.Decl()))).PrepareSurface())
        case st.PointerT:
            if !past{return requirePreparedStructSet(promoted.ApplyIn(s,true,typ.Elem()).PrepareRef())}
        case *st.StructT:
            items:=typ.Decl().Embedded()
            sets:=make([]scopedPreparedStructSet,0,items.Len())
            for _,e:=range items.Values(){
                ctx:=typ.Context().(scopedEmbeddedContext)
                et:=ctx.MiscTypeIn(s,e.Typ)
                set:=unionPreparedStructSets(suffix.ApplyIn(s,false,et),promoted.ApplyIn(s,false,et))
                sets=append(sets,requirePreparedStructSet(set.PreparePromote(ctx.CreateEmbbedIn(s,e),preparedEmbeddedAdmitted)))
            }
            return t.unionPreparedStructVector(sets)
        case *st.InterfaceT:
            if !past{return suffix.ApplyIn(s,false,typ)}
        }
        return t.emptyPreparedStructSet()
    }
    return &sourcebase.ScopedCachedAttribute[st.Type,scopedPreparedStructSet]{
        Name:"structMemberSet",Node:node,Compute:func(s *sourcebase.AttributeScope,x st.Type) scopedPreparedStructSet {
            if single,ok:=st.Single.Unapply(x);ok{
                return unionPreparedStructSets(suffix.ApplyIn(s,false,single),promoted.ApplyIn(s,false,single))
            }
            return t.emptyPreparedStructSet()
        },
    }
}
