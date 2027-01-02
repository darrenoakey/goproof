// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/silver")
type sourcePredefWitness struct{
 self *sourcePredefWitness;access func(*PredefT)(first,known bool)
 ids *sourceIdentifierModuleWitness;vars *sourceVarModuleWitness;modules *sourceAtomicSortModuleWitness
 factories *sourceSelectedFactoryWitness;bigIntModule func()bool
}
func(w *sourcePredefWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.ids.known()&&w.vars.known()&&w.modules!=nil&&w.vars.modules==w.modules&&w.factories.known()&&w.bigIntModule!=nil}
type sourcePredefOwner struct{self *PredefT;witness *sourcePredefWitness;qs,qr *Var;zero,one *IntLiteral}
func sourcePredefCreateVar(name,sort string,w *sourcePredefWitness)(*Var,bool){
 module,k:=sourceVarModule(w.vars);if !k{return nil,false}
 idModule,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};id,k:=sourceIdentifierApply(idModule,name,w.ids);if !k{return nil,false}
 s,k:=sourceAtomicSort(sort,w.modules);if !k{return nil,false};return sourceVarFactoryApply(module,id,s,false,w.vars)
}
func sourcePredefCreateInt(value int32,w *sourcePredefWitness)(*IntLiteral,bool){
 if !sourceSelectedFactoryModule(IntLiteralObj,w.factories)||!w.bigIntModule(){return nil,false}
 n,k:=scallop.SourceScalaBigIntCachedInt(value);if !k{return nil,false};return sourceIntLiteralApply(IntLiteralObj,n,w.factories,w.modules)
}
func sourcePredefKnown(x *PredefT,w *sourcePredefWitness)bool{
 if x==nil||x!=Predef||!w.known()||x.sourcePredef==nil{return false};o:=x.sourcePredef
 if o.self!=x||o.witness!=w||!sourceVarKnown(o.qs)||!sourceVarKnown(o.qr)||!sourceIntLiteralKnown(o.zero)||!sourceIntLiteralKnown(o.one){return false}
 qname,k:=sourceIdentifierStringValue(o.qs.id);if !k||qname!="s@$"||o.qs.sort!=Snap||o.qs.isWildcard{return false}
 rname,k:=sourceIdentifierStringValue(o.qr.id);if !k||rname!="r"||o.qr.sort!=Ref||o.qr.isWildcard{return false}
 z,k:=scallop.SourceScalaBigIntCachedValue(o.zero.sourceIntLiteral.number);if !k||z!=0{return false}
 one,k:=scallop.SourceScalaBigIntCachedValue(o.one.sourceIntLiteral.number);return k&&one==1
}
func sourcePredefModule(w *sourcePredefWitness)(*PredefT,bool){
 if !w.known(){return nil,false};x:=Predef;first,k:=w.access(x);if !k{return nil,false}
 if first{
  if x.sourcePredef!=nil{return nil,false};o:=&sourcePredefOwner{self:x,witness:w}
  // Original eager module four vals in order. Reuse the existing cells,
  // reject prior native initialized cells rather than promote.
  o.qs,k=x.qs.GetQualified(func()(*Var,bool){return sourcePredefCreateVar("s@$","Snap",w)},func(*Var)bool{return false});if !k{return nil,false}
  o.qr,k=x.qr.GetQualified(func()(*Var,bool){return sourcePredefCreateVar("r","Ref",w)},func(*Var)bool{return false});if !k{return nil,false}
  o.zero,k=x.zero.GetQualified(func()(*IntLiteral,bool){return sourcePredefCreateInt(0,w)},func(*IntLiteral)bool{return false});if !k{return nil,false}
  o.one,k=x.one.GetQualified(func()(*IntLiteral,bool){return sourcePredefCreateInt(1,w)},func(*IntLiteral)bool{return false});if !k{return nil,false}
  x.sourcePredef=o
 }
 return x,sourcePredefKnown(x,w)
}
func (x *PredefT)requireSourcePredef(){if x.sourcePredef==nil||!sourcePredefKnown(x,x.sourcePredef.witness){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source predef module unavailable"})}}
