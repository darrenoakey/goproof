// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Terms.scala actual True / False stable case objects.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/silver";"gobra-direct/viper/deps/scalavalue")
type sourceBooleanLiteralWitness struct{self *sourceBooleanLiteralWitness;sorts *sourceAtomicSortModuleWitness;access func(string,BooleanLiteral)(first,known bool)}
func(w *sourceBooleanLiteralWitness)known()bool{return w!=nil&&w.self==w&&w.sorts!=nil&&w.sorts.self==w.sorts&&w.access!=nil}
type sourceBooleanLiteralOwner struct{self BooleanLiteral;witness *sourceBooleanLiteralWitness;sort Sort;value bool;name string;stringLazy rt.Lazy[string];stringKnown bool}
func sourceBooleanLiteralFields(v Term)(*sourceBooleanLiteralOwner,bool){
    var o *sourceBooleanLiteralOwner;var value bool;name:="False"
    switch x:=v.(type){case *TrueObjT:if x==nil||x!=TrueObj||x.Self()!=x{return nil,false};o=x.sourceBoolean;value=true;name="True"
    case *FalseObjT:if x==nil||x!=FalseObj||x.Self()!=x{return nil,false};o=x.sourceBoolean
    default:return nil,false}
    return o,o!=nil&&o.self==v&&o.witness.known()&&o.sort==Bool&&sourceSortKnown(o.sort)&&o.value==value&&o.name==name
}
func sourceBooleanLiteralKnown(v Term)bool{_,k:=sourceBooleanLiteralFields(v);return k}
func sourceBooleanLiteralAccess(value bool,w *sourceBooleanLiteralWitness)(Term,bool){
    if !w.known(){return nil,false}
    var v BooleanLiteral;var owner **sourceBooleanLiteralOwner;var prior *bool;name:="False"
    if value{v=TrueObj;owner=&TrueObj.sourceBoolean;prior=&TrueObj.sourceNativeBoolean;name="True"}else{v=FalseObj;owner=&FalseObj.sourceBoolean;prior=&FalseObj.sourceNativeBoolean}
    first,k:=w.access(name,v);if !k{return nil,false}
    if first{
        if *owner!=nil||*prior{return nil,false}
        // Original inherited BooleanTerm eager Bool then concrete val.
        sort,k:=sourceAtomicSort("Bool",w.sorts);if !k{return nil,false}
        *owner=&sourceBooleanLiteralOwner{self:v,witness:w,sort:sort,value:value,name:name}
    }
    o,k:=sourceBooleanLiteralFields(v);return v,k&&o.witness==w
}
func sourceBooleanLiteralString(v Term)(string,bool){
    o,k:=sourceBooleanLiteralFields(v);if !k{return "",false}
    return o.stringLazy.GetQualified(func()(string,bool){o.stringKnown=true;return o.name,true},func(string)bool{return o.stringKnown})
}
func sourceBooleanLiteralHash(v Term)(uint32,bool){o,k:=sourceBooleanLiteralFields(v);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(o.name)}
func(x *TrueObjT)requireSourceBooleanLiteral(){if !sourceBooleanLiteralKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source True owner"})}}
func(x *FalseObjT)requireSourceBooleanLiteral(){if !sourceBooleanLiteralKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source False owner"})}}
