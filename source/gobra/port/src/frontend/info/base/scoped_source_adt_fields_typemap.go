// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra Type.scala76–84 and GhostTypeTyping.scala72–76:
// actual field Vector then eager adtDecl, fields.toMap, declaredType.
package base
import(
    ast "gobra-direct/ast/frontend"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
    "reflect"
    "unicode/utf8"
)
type sourceAdtFieldsUnavailable struct{}
func(sourceAdtFieldsUnavailable)Error()string{return "actual ADT fields Vector/Map unavailable"}
type sourceAdtFieldCell struct{_ byte}
type ScopedSourceAdtFieldVector struct{identity any;fields []AdtFieldEntry}
type sourceAdtFieldsMap struct{owner *AdtClauseT;vector ScopedSourceAdtFieldVector;typemap scalachamp.Map[string,Type]}
func sourceAdtTypeKnown(t Type)bool{
    v:=reflect.ValueOf(t)
    return v.IsValid()&&v.Kind()==reflect.Pointer&&!v.IsNil()
}
func sourceAdtFieldVector(fields []AdtFieldEntry)ScopedSourceAdtFieldVector{
    if len(fields)==0{return ScopedSourceAdtFieldVector{identity:ast.SourceCanonicalVector0Reference()}}
    return ScopedSourceAdtFieldVector{identity:&sourceAdtFieldCell{},fields:append([]AdtFieldEntry(nil),fields...)}
}
func(v ScopedSourceAdtFieldVector)known()bool{
    if len(v.fields)==0{return v.identity==ast.SourceCanonicalVector0Reference()}
    id,ok:=v.identity.(*sourceAdtFieldCell)
    if !ok||id==nil{return false}
    for _,field:=range v.fields{if !utf8.ValidString(field.Name)||!sourceAdtTypeKnown(field.Type){return false}}
    return true
}
// Actual clause.args.flatMap(_.fields.map(f => f.id.name -> type(f.typ))).
func ScopedSourceMapAdtClauseFields(n *ast.PAdtClause,typ func(ast.PType)Type)ScopedSourceAdtFieldVector{
    if n==nil||typ==nil{panic(sourceAdtFieldsUnavailable{})}
    var fields []AdtFieldEntry
    for i:=0;i<n.Args.Len();i++{
        group:=n.Args.At(i)
        if group==nil{panic(sourceAdtFieldsUnavailable{})}
        mapped:=make([]AdtFieldEntry,group.Fields.Len())
        for j:=range mapped{
            f:=group.Fields.At(j)
            mapped[j]=AdtFieldEntry{Name:f.Id.Name,Type:typ(f.Typ)}
        }
        // The complete inner map precedes outer builder append.
        fields=append(fields,mapped...)
    }
    return sourceAdtFieldVector(fields)
}
func sourceAdtFieldMap(v ScopedSourceAdtFieldVector)scalachamp.Map[string,Type]{
    if !v.known(){panic(sourceAdtFieldsUnavailable{})}
    keys,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return a==b,true},
        // Builder/add and contains/get do not require reference identity.
        // No String reference witness is retained for broader map use.
        func(a,b string)(bool,bool){return false,false})
    if !known{panic(sourceAdtFieldsUnavailable{})}
    ops,known:=scalachamp.NewMapOps(keys,func(a,b Type)(bool,bool){
        if !sourceAdtTypeKnown(a)||!sourceAdtTypeKnown(b){return false,false}
        return a==b,true
    })
    if !known{panic(sourceAdtFieldsUnavailable{})}
    b,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known{panic(sourceAdtFieldsUnavailable{})}
    for _,field:=range v.fields{if !b.Add(field.Name,field.Type){panic(sourceAdtFieldsUnavailable{})}}
    return b.Result()
}
func NewScopedSourceAdtClauseT(name string,v ScopedSourceAdtFieldVector,decl *ast.PAdtClause,typeDecl *ast.PTypeDef,context ContextualTypeContext)*AdtClauseT{
    if !v.known()||decl==nil||typeDecl==nil{panic(sourceAdtFieldsUnavailable{})}
    // Original PrettyType superclass/field product before eager body:
    // val adtDecl then fields.toMap then declaredType. Owner unpublished.
    result:=&AdtClauseT{prettyType:newPrettyType(func()string{return name}),name:name,fields:append([]AdtFieldEntry(nil),v.fields...),decl:decl,typeDecl:typeDecl,context:context}
    result.adtDecl=rt.As[*ast.PAdtType](typeDecl.Right)
    m:=sourceAdtFieldMap(v)
    result.declaredType=NewDeclaredT(typeDecl,context)
    result.sourceFields=&sourceAdtFieldsMap{owner:result,vector:v,typemap:m}
    return result
}
func(t *AdtClauseT)ScopedSourceFieldsMarked()bool{return t!=nil&&t.sourceFields!=nil}
func(t *AdtClauseT)sourceFieldsOwner()*sourceAdtFieldsMap{
    if t==nil||t.sourceFields==nil||t.sourceFields.owner!=t||!t.sourceFields.vector.known()||
        len(t.fields)!=len(t.sourceFields.vector.fields){panic(sourceAdtFieldsUnavailable{})}
    for i,f:=range t.fields{
        original:=t.sourceFields.vector.fields[i]
        if !sourceAdtTypeKnown(f.Type)||f.Name!=original.Name||f.Type!=original.Type{panic(sourceAdtFieldsUnavailable{})}
    }
    return t.sourceFields
}
func(t *AdtClauseT)ScopedSourceTypeMap()scalachamp.Map[string,Type]{return t.sourceFieldsOwner().typemap}
func(t *AdtClauseT)ScopedSourceFieldValues()[]AdtFieldEntry{return append([]AdtFieldEntry(nil),t.sourceFieldsOwner().vector.fields...)}

// Actual selected AdtClauseT.fields.map(_._2), using owner-bound source
// field occurrences rather than inferring a Vector from native Fields().
func(t *AdtClauseT)ScopedSourceAdtFieldTypes()ScopedSourceFrontendTypeVector{
    fields:=t.sourceFieldsOwner().vector.fields
    if len(fields)==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,len(fields))
    for i,f:=range fields{values[i]=f.Type}
    result:=ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
    if !result.known(){panic(sourceAdtFieldsUnavailable{})}
    return result
}


// Actual first-list fields vector of the original source AdtClauseT.
// The eagerly derived map is not an equality product field.
func(t *AdtClauseT)ScopedSourceAdtFieldsVector()(ScopedSourceAdtFieldVector,bool){
    if t==nil||t.sourceFields==nil||t.sourceFields.owner!=t||
        !t.sourceFields.vector.known()||len(t.fields)!=len(t.sourceFields.vector.fields)||
        !utf8.ValidString(t.name){return ScopedSourceAdtFieldVector{},false}
    v:=t.sourceFields.vector
    for i,f:=range t.fields{
        original:=v.fields[i]
        if !sourceAdtTypeKnown(f.Type)||f.Name!=original.Name||f.Type!=original.Type{return ScopedSourceAdtFieldVector{},false}
    }
    return v,true
}
// Actual first-list fields Vector[(String,Type)]. The selected producer
// creates a fresh Tuple2 for every mapped field, so distinct produced
// vector occurrences use ordered String then Type equality; the shared
// vector itself short circuits before any element. No generic tuple refs.
func(v ScopedSourceAdtFieldVector)ScopedSourceCaseEquals(other ScopedSourceAdtFieldVector,eq func(Type,Type)bool)(bool,bool){
    if !v.known()||!other.known()||eq==nil{return false,false}
    if v.identity==other.identity{return true,true}
    if len(v.fields)!=len(other.fields){return false,true}
    for i,f:=range v.fields{
        right:=other.fields[i]
        if f.Name!=right.Name||!eq(f.Type,right.Type){return false,true}
    }
    return true,true
}

// Actual retained frontend field Tuple2 Vector's selected map callback.
// No native slice admission and no extra Type query.
func(v ScopedSourceAdtFieldVector)Each(f func(string,Type)bool)bool{
    if !v.known()||f==nil{panic(sourceAdtFieldsUnavailable{})}
    for _,field:=range v.fields{if !f(field.Name,field.Type){return false}}
    return true
}
