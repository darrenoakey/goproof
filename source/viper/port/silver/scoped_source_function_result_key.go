// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Function.result = Result(typ)() and Result primary product.
// Selected retained source Function types; metadata not in key law.
package silver
import "gobra-direct/viper/deps/scalavalue"
type sourceFunctionResultOwner struct{self *Result;typ Type;nameKnown bool}
func sourceFunctionResult(f *Function)(*Result,bool){
 if _,k:=ScopedSourceSiliconFunctionFormals(f);!k{return nil,false}
 typ:=f.Typ()
 if !sourceLocalVarTypeAdmitted(typ,make(map[Type]bool)){return nil,false}
 // Original fresh Result with independently defaulted second list.
 // Existing constructor retains actual default metadata singletons.
 r:=NewResult(typ,NoPosition,NoInfo,NoTrafos)
 r.sourceResult=&sourceFunctionResultOwner{self:r,typ:typ};return r,ScopedSourceFunctionResultKnown(r)
}
func ScopedSourceFunctionResultKnown(r *Result)bool{
 return r!=nil&&r.sourceResult!=nil&&r.sourceResult.self==r&&r.Self()==r&&r.sourceResult.typ==r.typ&&r.pos==NoPosition&&r.info==NoInfo&&r.errT==NoTrafos&&sourceLocalVarTypeAdmitted(r.typ,make(map[Type]bool))
}
func (r *Result)Typ()Type{if r.sourceResult!=nil&&!ScopedSourceFunctionResultKnown(r){panic(SourceAnnotationInfoUnavailable{Stage:"source Result type owner"})};return r.typ}
func ScopedSourceFunctionResultHash(r *Result)(uint32,bool){
 if !ScopedSourceFunctionResultKnown(r){return 0,false};h,k:=SourceTypeHash(r.typ);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("Result",h)
}
func ScopedSourceFunctionResultEqual(a,b *Result)(bool,bool){
 if !ScopedSourceFunctionResultKnown(a)||!ScopedSourceFunctionResultKnown(b){return false,false};if a==b{return true,true};return SourceTypeEqual(a.typ,b.typ)
}
