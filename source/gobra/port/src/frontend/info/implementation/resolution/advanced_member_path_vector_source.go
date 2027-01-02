// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra AdvancedMemberSet.scala and MemberPath.scala,
// baa53cceb32035d0edf36bad9f132a92a16d8d06; Scala 2.13.18 Vector.
// Only actual prepared init/updatePath producer: immutable Vector reference
// and ordered element projection, not a general Vector backing tree.
package resolution

import (
    "reflect"
    "unicode/utf8"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
)

var (
    sourceMemberUnderlying = &Underlying{}
    sourceMemberDeref = &Deref{}
    sourceMemberRef = &Ref{}
)

type sourceMemberPathOccurrence struct {
    value MemberPath
    embedded *st.Embbed
    id string
}

func newSourceMemberPathOccurrence(p MemberPath)(sourceMemberPathOccurrence,bool){
    out:=sourceMemberPathOccurrence{value:p}
    switch x:=p.(type){
    case *Underlying:return out,x!=nil&&x==sourceMemberUnderlying
    case *Deref:return out,x!=nil&&x==sourceMemberDeref
    case *Ref:return out,x!=nil&&x==sourceMemberRef
    case *Next:
        if x==nil||x.Decl==nil{return out,false}
        out.embedded=x.Decl
    case *EmbeddedInterface:
        if x==nil||!utf8.ValidString(x.Id){return out,false}
        out.id=x.Id
    default:return out,false
    }
    return out,true
}
func (o sourceMemberPathOccurrence) known()bool{
    x,ok:=newSourceMemberPathOccurrence(o.value)
    return ok&&x.embedded==o.embedded&&x.id==o.id
}

type sourceMemberPathCell struct{elements []sourceMemberPathOccurrence}
type sourceMemberPathVector struct{
    identity any
    cell *sourceMemberPathCell
}
func sourceMemberPathEmpty()sourceMemberPathVector{
    return sourceMemberPathVector{identity:ast.SourceCanonicalVector0Reference()}
}
func (v sourceMemberPathVector) known()bool{
    if v.cell==nil{return v.identity==ast.SourceCanonicalVector0Reference()}
    if v.identity!=v.cell||len(v.cell.elements)==0{return false}
    for _,o:=range v.cell.elements{if !o.known(){return false}}
    return true
}
func (v sourceMemberPathVector) prepend(p MemberPath)(sourceMemberPathVector,bool){
    if !v.known(){return sourceMemberPathVector{},false}
    o,ok:=newSourceMemberPathOccurrence(p);if !ok{return sourceMemberPathVector{},false}
    elems:=[]sourceMemberPathOccurrence{o}
    if v.cell!=nil{elems=append(elems,v.cell.elements...)}
    cell:=&sourceMemberPathCell{elements:elems}
    return sourceMemberPathVector{identity:cell,cell:cell},true
}
func (v sourceMemberPathVector) values()[]MemberPath{
    if v.cell==nil{return []MemberPath{}}
    out:=make([]MemberPath,len(v.cell.elements))
    for i,o:=range v.cell.elements{out[i]=o.value}
    return out
}

type sourceMemberRecordOwner[M st.TypeMember] struct{
    self *Record[M]
    member M
    path sourceMemberPathVector
    length int
}
// Technical reference admission only, no structural reflection or hash.
// The actual prepared member callbacks already qualify the product.
func sourceSameMemberReference[M st.TypeMember](a,b M)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Type()==y.Type()&&x.Kind()==reflect.Pointer&&
        !x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func newPreparedSourceRecord[M st.TypeMember](member M,path sourceMemberPathVector,length int)(*Record[M],bool){
    if !sourceSameMemberReference(member,member)||!path.known()||int64(length)< -2147483648||int64(length)>2147483647{return nil,false}
    r:=&Record[M]{Member:member,Path:path.values(),Length:length}
    r.sourceRecord=&sourceMemberRecordOwner[M]{self:r,member:member,path:path,length:length}
    return r,true
}
func (r *Record[M]) sourceRecordKnown()bool{
    if r==nil||r.sourceRecord==nil{return false}
    o:=r.sourceRecord
    if o.self!=r||!sourceSameMemberReference(r.Member,o.member)||r.Length!=o.length||!o.path.known(){return false}
    return o.path.matchesValues(r.Path)
}
func(v sourceMemberPathVector)matchesValues(path []MemberPath)bool{
    if !v.known(){return false}
    if v.cell==nil{return len(path)==0}
    if len(path)!=len(v.cell.elements){return false}
    for i,x:=range v.cell.elements{
        // Check exact admitted concrete reference before interface equality.
        switch p:=path[i].(type){
        case *Underlying:q,ok:=x.value.(*Underlying);if !ok||p!=q{return false}
        case *Deref:q,ok:=x.value.(*Deref);if !ok||p!=q{return false}
        case *Ref:q,ok:=x.value.(*Ref);if !ok||p!=q{return false}
        case *Next:q,ok:=x.value.(*Next);if !ok||p!=q{return false}
        case *EmbeddedInterface:q,ok:=x.value.(*EmbeddedInterface);if !ok||p!=q{return false}
        default:return false
        }
    }
    return true
}
// Read-only typed view of the actual retained source path Vector. No
// arbitrary slice constructor; copied view retains the original cell.
type SourceMemberPathView struct{path sourceMemberPathVector}
func(v SourceMemberPathView)Known()bool{return v.path.known()}
func(v SourceMemberPathView)MatchesProjection(p []MemberPath)bool{return v.path.matchesValues(p)}
func(v SourceMemberPathView)Values()[]MemberPath{
    if !v.Known(){panic("unqualified retained source member path")}
    return v.path.values()
}

// Exact selected Vector.foldLeft over the retained path's elements.
// Empty returns the original accumulator; each callback precedes the
// next actual path element. No arbitrary slice or host map admission.
func FoldSourceMemberPath[A any](path SourceMemberPathView,base A,f func(A,MemberPath)A)(A,bool){
    if !path.Known()||f==nil{return base,false}
    if path.path.cell==nil{return base,true}
    for _,element:=range path.path.cell.elements{
        if !element.known(){return base,false}
        base=f(base,element.value)
    }
    return base,true
}
