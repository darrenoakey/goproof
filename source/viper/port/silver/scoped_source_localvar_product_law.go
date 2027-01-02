// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74
// Expression.scala745, Program.scala543: actual LocalVar / LocalVarDecl
// first-list products and separate metadata. Outline's immutable Set and
// List.distinct need the LocalVar value law, not EntityHash or pointer hash.
// This is an independently bounded product prerequisite only.
package silver

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scalavalue"
)

// Only finite pure Type products with the previously reviewed recursive
// equality and hash law. This is a domain check, not a hash call or source
// equality callback. Never admit Domain/ADT/backend Map projections here;
// those require a separate retained source collection law. Use an active
// path, not a visited set, so DAG-shared concrete Type children stay valid.
func sourceLocalVarTypeAdmitted(t Type,active map[Type]bool)bool{
    tag,known:=SourceMeasureTypeTag(t)
    if !known{return false}
    switch tag{
    case "Int","Bool","Perm","Ref","InternalType","Wand":return true
    case "TypeVar":return utf8.ValidString(t.(*TypeVar).Name())
    case "SeqType","SetType","MultisetType","MapType":
        if active[t]{return false}
        active[t]=true
        defer delete(active,t)
        fields,known:=SourceMeasureTypeFieldsOf(t)
        if !known{return false}
        for _,child:=range fields.Children{
            if !sourceLocalVarTypeAdmitted(child,active){return false}
        }
        return true
    case "DomainType":
        d:=t.(*DomainType)
        if ScopedSourceEmptyDomainTypeMarked(d){return scopedSourceEmptyDomainTypeKnown(d)&&utf8.ValidString(d.domainName)}
        if ScopedSourceVectorDomainTypeMarked(d){
            if !scopedSourceVectorDomainTypeKnown(d)||active[t]{return false}
            active[t]=true;defer delete(active,t)
            o:=d.sourceVectorDomainType
            if !utf8.ValidString(o.name){return false}
            // Private stored occurrence validation, no new source
            // Map traversal/hash/equality callback during admission.
            for _,p:=range o.partial.owner.entries{
                if !sourceDomainTypeKeyKnown(p.F1)||!sourceLocalVarTypeAdmitted(p.F2,active){return false}
            }
            return true
        }
        if !scopedSourceDomainTypeKnown(d)||active[t]{return false}
        active[t]=true
        defer delete(active,t)
        o:=d.sourceDomainType
        return utf8.ValidString(o.name)&&sourceDomainTypeKeyKnown(o.partial.pair.key)&&sourceLocalVarTypeAdmitted(o.partial.pair.value,active)
    default:return false
    }
}

func SourceLocalVarAdmitted(a *LocalVar)bool{
    return a!=nil&&utf8.ValidString(a.Name())&&sourceLocalVarTypeAdmitted(a.Typ(),make(map[Type]bool))
}

// Source self equality is reflexive before first-list demand. For distinct
// values compare name then type, preserving the source short circuit.
func SourceLocalVarEqual(a,b *LocalVar)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=SourceCauseStringEqual(a.Name(),b.Name())
    if !same||!known{return same,known}
    return SourceCauseTypeEqual(a.Typ(),b.Typ(),make(map[SourceCauseTypePair]bool))
}
func SourceLocalVarSame(a,b *LocalVar)(bool,bool){
    if a==nil||b==nil{return false,false}
    return a==b,true
}
func SourceLocalVarHash(a *LocalVar)(uint32,bool){
    if a==nil{return 0,false}
    name,known:=scalavalue.ScalaUTF16StringHash(a.Name())
    if !known{return 0,false}
    typ:=a.Typ()
    if !sourceLocalVarTypeAdmitted(typ,make(map[Type]bool)){return 0,false}
    h,known:=SourceTypeHash(typ)
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("LocalVar",name,h)
}

// Declaration type comparison in extractLocal uses the same closed Type
// domain, with source pair-cycle refusal; source lookup by name is separate.
// No LocalVarDecl.localVar lazy attribute is demanded here.
func SourceLocalVarDeclarationTypeEqual(d *LocalVarDecl,l *LocalVar)(bool,bool){
    if d==nil||l==nil{return false,false}
    return SourceCauseTypeEqual(d.Typ(),l.Typ(),make(map[SourceCauseTypePair]bool))
}
