// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala:28-39, MemberPath.scala:11-19,
// baa53cceb32035d0edf36bad9f132a92a16d8d06; Scala 2.13.18 Tuple2,
// Tuple3, Some, None, synthetic product hash/equality and Vector value law.
// Dormant carrier contracts only. No mapped Set, unzip, toMap, duplicate
// union or path-transform result is claimed here.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
    "unicode/utf8"
)

// Every callback belongs to an independently admitted actual member product.
// Next carries Embbed (not the current record's M); the caller must supply
// the separate reviewed Field/Embbed product law for that source field.
// Admission must not evaluate attributes or call hash/equality as a proxy.
type preparedMemberUnionProductLaw[M st.TypeMember] struct {
    admitMember func(M)bool
    memberHash func(M)(uint32,bool)
    memberEqual func(M,M)(bool,bool)
    admitEmbedded func(*st.Embbed)bool
    embeddedHash func(*st.Embbed)(uint32,bool)
    embeddedEqual func(*st.Embbed,*st.Embbed)(bool,bool)
}

func (l preparedMemberUnionProductLaw[M]) valid() bool {
    return l.admitMember!=nil&&l.memberHash!=nil&&l.memberEqual!=nil&&
        l.admitEmbedded!=nil&&l.embeddedHash!=nil&&l.embeddedEqual!=nil
}

// The source's Underlying/Deref/Ref are case objects. Native nonnil concrete
// marker pointers of those classes represent the same source singleton; Go
// pointer equality on their zero-sized native allocation is not the law.
func (l preparedMemberUnionProductLaw[M]) admitPath(p MemberPath) bool {
    switch x:=p.(type){
    case *Underlying:return x!=nil
    case *Deref:return x!=nil
    case *Ref:return x!=nil
    case *Next:return x!=nil&&x.Decl!=nil&&l.admitEmbedded(x.Decl)
    case *EmbeddedInterface:return x!=nil&&utf8.ValidString(x.Id)
    default:return false
    }
}
func (l preparedMemberUnionProductLaw[M]) hashPath(p MemberPath) (uint32,bool) {
    if !l.admitPath(p){return 0,false}
    switch x:=p.(type){
    case *Underlying:return util.ScalaCaseClassValueHash("Underlying")
    case *Deref:return util.ScalaCaseClassValueHash("Deref")
    case *Ref:return util.ScalaCaseClassValueHash("Ref")
    case *Next:
        h,ok:=l.embeddedHash(x.Decl);if !ok{return 0,false}
        return util.ScalaCaseClassValueHash("Next",h)
    case *EmbeddedInterface:
        id,ok:=util.ScalaUTF16StringHash(x.Id);if !ok{return 0,false}
        return util.ScalaCaseClassValueHash("EmbeddedInterface",id)
    default:return 0,false
    }
}
func (l preparedMemberUnionProductLaw[M]) equalPath(left,right MemberPath) (bool,bool) {
    if !l.admitPath(left)||!l.admitPath(right){return false,false}
    switch a:=left.(type){
    case *Underlying:_,ok:=right.(*Underlying);return ok,true
    case *Deref:_,ok:=right.(*Deref);return ok,true
    case *Ref:_,ok:=right.(*Ref);return ok,true
    case *Next:
        b,ok:=right.(*Next);if !ok{return false,true}
        if a==b{return true,true}
        return l.embeddedEqual(a.Decl,b.Decl)
    case *EmbeddedInterface:
        b,ok:=right.(*EmbeddedInterface);if !ok{return false,true}
        return a.Id==b.Id,true
    default:return false,false
    }
}

// Actual prepared Tuple3 and source-path Vector references. Immutable
// Vector equality uses the actual retained reference before ordered
// elements, never native slice identity.
func (l preparedMemberUnionProductLaw[M]) admitRecord(r *Record[M]) bool {
    if r==nil||!r.sourceRecordKnown()||!l.admitMember(r.Member){return false}
    for _,p:=range r.Path{if !l.admitPath(p){return false}}
    return true
}
func (l preparedMemberUnionProductLaw[M]) hashRecord(r *Record[M]) (uint32,bool) {
    if !l.admitRecord(r){return 0,false}
    member,ok:=l.memberHash(r.Member);if !ok{return 0,false}
    path:=make([]uint32,0,len(r.Path))
    for _,p:=range r.Path{h,ok:=l.hashPath(p);if !ok{return 0,false};path=append(path,h)}
    // Scala Int universal hash is its 32-bit signed value. The uint32
    // representation preserves that exact bit pattern for product mixing.
    return util.ScalaCaseClassValueHash("Tuple3",member,util.ScalaVectorValueHash(path),uint32(int32(r.Length)))
}
func (l preparedMemberUnionProductLaw[M]) equalRecord(a,b *Record[M]) (bool,bool) {
    if !l.admitRecord(a)||!l.admitRecord(b){return false,false}
    if a==b{return true,true}
    eq,ok:=l.memberEqual(a.Member,b.Member);if !ok||!eq{return eq,ok}
    if a.sourceRecord.path.identity==b.sourceRecord.path.identity{return a.Length==b.Length,true}
    if len(a.Path)!=len(b.Path){return false,true}
    for i,p:=range a.Path{
        eq,ok:=l.equalPath(p,b.Path[i]);if !ok||!eq{return eq,ok}
    }
    return a.Length==b.Length,true
}

func (l preparedMemberUnionProductLaw[M]) admitBinding(b *preparedMemberUnionBinding[M]) bool {
    return b!=nil&&b.name.valid()&&l.admitRecord(b.record)
}
func (l preparedMemberUnionProductLaw[M]) hashBinding(b *preparedMemberUnionBinding[M]) (uint32,bool) {
    if !l.admitBinding(b){return 0,false}
    name,ok:=b.name.Hash();if !ok{return 0,false}
    record,ok:=l.hashRecord(b.record);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",name,record)
}
func (l preparedMemberUnionProductLaw[M]) equalBinding(a,b *preparedMemberUnionBinding[M]) (bool,bool) {
    if !l.admitBinding(a)||!l.admitBinding(b){return false,false}
    if a==b{return true,true}
    // String constructor values compare exactly in the reviewed UTF-16
    // source domain. They do not prove JVM String reference identity.
    eq,ok:=a.name.Equal(b.name);if !ok||!eq{return eq,ok}
    return l.equalRecord(a.record,b.record)
}

// nil is the one source None singleton, not an absent native object whose
// identity is guessed. Every nonnil carrier is the fresh boxed Some(name)
// produced by the exact winner mapper, with distinct reference identity.
func admitPreparedUnionOption(o *preparedMemberUnionSome) bool {
    return o==nil||o.name.valid()
}
func hashPreparedUnionOption(o *preparedMemberUnionSome) (uint32,bool) {
    if !admitPreparedUnionOption(o){return 0,false}
    if o==nil{return util.ScalaCaseClassValueHash("None")}
    name,ok:=o.name.Hash();if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Some",name)
}
func equalPreparedUnionOption(a,b *preparedMemberUnionSome) (bool,bool) {
    if !admitPreparedUnionOption(a)||!admitPreparedUnionOption(b){return false,false}
    if a==b{return true,true}
    if a==nil||b==nil{return false,true}
    return a.name.Equal(b.name)
}

func (l preparedMemberUnionProductLaw[M]) admitPair(p *preparedMemberUnionPair[M]) bool {
    return p!=nil&&l.admitBinding(p.binding)&&admitPreparedUnionOption(p.duplicate)
}
func (l preparedMemberUnionProductLaw[M]) hashPair(p *preparedMemberUnionPair[M]) (uint32,bool) {
    if !l.admitPair(p){return 0,false}
    binding,ok:=l.hashBinding(p.binding);if !ok{return 0,false}
    duplicate,ok:=hashPreparedUnionOption(p.duplicate);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",binding,duplicate)
}
func (l preparedMemberUnionProductLaw[M]) equalPair(a,b *preparedMemberUnionPair[M]) (bool,bool) {
    if !l.admitPair(a)||!l.admitPair(b){return false,false}
    if a==b{return true,true}
    eq,ok:=l.equalBinding(a.binding,b.binding);if !ok||!eq{return eq,ok}
    return equalPreparedUnionOption(a.duplicate,b.duplicate)
}

// The three separate element domains are needed by keys.map and the two
// unzip builders. Their reference callbacks compare the actual distinct
// boxed objects, never their hashes. Factory selection is the caller's
// responsibility: compact Set and promoted HashSet are different sources.
type preparedUnionCarrierOps[M st.TypeMember] struct {
    pairs *scalachamp.Ops[*preparedMemberUnionPair[M]]
    bindings *scalachamp.Ops[*preparedMemberUnionBinding[M]]
    options *scalachamp.Ops[*preparedMemberUnionSome]
}
func preparedMemberUnionCarrierOps[M st.TypeMember](l preparedMemberUnionProductLaw[M]) (preparedUnionCarrierOps[M],bool) {
    var zero preparedUnionCarrierOps[M]
    if !l.valid(){return zero,false}
    pairs,ok:=scalachamp.NewOps(l.hashPair,l.equalPair,func(a,b *preparedMemberUnionPair[M])(bool,bool){
        if !l.admitPair(a)||!l.admitPair(b){return false,false}
        return a==b,true
    });if !ok{return zero,false}
    bindings,ok:=scalachamp.NewOps(l.hashBinding,l.equalBinding,func(a,b *preparedMemberUnionBinding[M])(bool,bool){
        if !l.admitBinding(a)||!l.admitBinding(b){return false,false}
        return a==b,true
    });if !ok{return zero,false}
    options,ok:=scalachamp.NewOps(hashPreparedUnionOption,equalPreparedUnionOption,func(a,b *preparedMemberUnionSome)(bool,bool){
        if !admitPreparedUnionOption(a)||!admitPreparedUnionOption(b){return false,false}
        return a==b,true
    });if !ok{return zero,false}
    return preparedUnionCarrierOps[M]{pairs:pairs,bindings:bindings,options:options},true
}

// A final union composition must preflight every original operand record,
// before constructing winners. Compact Set/Map and discarded tied/losing
// records can otherwise bypass hashing/equality. This does not create or
// evaluate any union result; it only checks the declared source domain.
func (l preparedMemberUnionProductLaw[M]) admitOperand(s *PreparedAdvancedMemberSet[M]) bool {
    if !l.valid()||s==nil||!s.UsesMemberNameDomain(s.domain){return false}
    if !s.internal.Each(func(e scalachamp.MapEntry[MemberNameReference,*Record[M]])bool{
        return e.Key.valid()&&l.admitRecord(e.Value)
    }){return false}
    return s.duplicates.Each(func(n MemberNameReference)bool{return n.valid()})
}
