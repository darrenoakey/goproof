// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Scala 2.13.18 Vector.scala36–64,345–360,1891–1977; Gobra
// Program.scala1603–1611 actual StructT.fields Vector[Field].
// Narrow immutable builder/mapped result and retained reference view;
// no generic Vector implementation or active field migration.
package internal

import frontend "gobra-direct/ast/frontend"

type sourceStructFieldsCell struct{ fields []*Field }

// cell is either the existing Scala Vector0 representation or one actual
// nonempty immutable typed cell. No additional identity token or parallel
// authoritative collection. Zero Go view is not the source Vector0.
type SourceStructFieldsVector struct{ cell any }

type sourceStructFieldsVectorUnavailable struct{}
func(sourceStructFieldsVectorUnavailable)Error()string{return "source StructT.fields Vector representation unavailable"}

func NewSourceStructFieldsVectorFromBuilderResult(fields []*Field)SourceStructFieldsVector{
    if len(fields)==0{return SourceStructFieldsVector{cell:frontend.SourceCanonicalVector0Reference()}}
    if int64(len(fields))>int64(1<<31-1){panic(sourceStructFieldsVectorUnavailable{})}
    return SourceStructFieldsVector{cell:&sourceStructFieldsCell{fields:append([]*Field(nil),fields...)}}
}

// The same builder result law applies to the actual source Vector.map
// producing StructT.withAddressability fields. No Vector.from(existing)
// call is implied; use the retained view for an unmodified source field.
func NewSourceStructFieldsVectorFromMappedResult(fields []*Field)SourceStructFieldsVector{
    return NewSourceStructFieldsVectorFromBuilderResult(fields)
}

func(v SourceStructFieldsVector) retainedFields()([]*Field,bool){
    if v.cell==nil{return nil,false}
    if v.cell==frontend.SourceCanonicalVector0Reference(){return nil,true}
    cell,ok:=v.cell.(*sourceStructFieldsCell)
    if !ok||cell==nil||len(cell.fields)==0{return nil,false}
    return cell.fields,true
}
func(v SourceStructFieldsVector) Len()int{
    fields,known:=v.retainedFields();if !known{panic(sourceStructFieldsVectorUnavailable{})}
    return len(fields)
}

// Ordered native projection only; not a new source Vector, not a mutable alias.
func(v SourceStructFieldsVector) Values()[]*Field{
    fields,known:=v.retainedFields();if !known{panic(sourceStructFieldsVectorUnavailable{})}
    return append([]*Field(nil),fields...)
}

func SourceStructFieldsVectorSame(a,b SourceStructFieldsVector)(bool,bool){
    if _,known:=a.retainedFields();!known{return false,false}
    if _,known:=b.retainedFields();!known{return false,false}
    return a.cell==b.cell,true
}
func SourceStructFieldsVectorEqual(a,b SourceStructFieldsVector)(bool,bool){
    left,known:=a.retainedFields();if !known{return false,false}
    right,known:=b.retainedFields();if !known{return false,false}
    if a.cell==b.cell{return true,true}
    return scopedSourceTypeComponentEqual(left,right)
}
func SourceStructFieldsVectorHash(v SourceStructFieldsVector)(uint32,bool){
    fields,known:=v.retainedFields();if !known{return 0,false}
    return scopedSourceTypeComponentHash(fields)
}

// Strict selected source StructT.fields map iteration, retaining actual
// field references and no materialized native slice projection.
func(v SourceStructFieldsVector)Each(f func(*Field)bool)bool{
    fields,known:=v.retainedFields()
    if !known||f==nil{panic(sourceStructFieldsVectorUnavailable{})}
    for _,field:=range fields{if !f(field){return false}}
    return true
}
