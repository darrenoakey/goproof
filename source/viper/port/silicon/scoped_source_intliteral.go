// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/silver")
type sourceIntLiteralOwner struct{self *IntLiteral;number *scallop.SourceScalaBigInt;sort Sort;stringKnown bool}
func sourceActualCreateIntLiteral(n *scallop.SourceScalaBigInt,modules *sourceAtomicSortModuleWitness)(*IntLiteral,bool){
 if _,k:=scallop.SourceScalaBigIntCachedValue(n);!k{return nil,false}
 x:=&IntLiteral{};x.InitSelf(x)
 // Original ArithmeticTerm inherited eager sort before concrete n equality field.
 sort,k:=sourceAtomicSort("Int",modules);if !k{return nil,false};x.initCF(x,n);x.sourceIntLiteral=&sourceIntLiteralOwner{self:x,number:n,sort:sort};return x,true
}
func sourceIntLiteralKnown(x *IntLiteral)bool{
 if x==nil||x.sourceIntLiteral==nil||x.Self()!=x||x.n!=nil{return false};o:=x.sourceIntLiteral
 if o.self!=x||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.number||o.sort!=Int||!sourceAtomicSortKnown(o.sort){return false};_,k:=scallop.SourceScalaBigIntCachedValue(o.number);return k
}
func sourceIntLiteralApply(module *IntLiteralObjT,n *scallop.SourceScalaBigInt,w *sourceSelectedFactoryWitness,modules *sourceAtomicSortModuleWitness)(*IntLiteral,bool){
 if !sourceSelectedFactoryKnown(module,w){return nil,false};fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateIntLiteral(n,modules)
}
func sourceIntLiteralString(x *IntLiteral)(string,bool){
 if !sourceIntLiteralKnown(x){return "",false};o:=x.sourceIntLiteral
 return x.toString.GetQualified(func()(string,bool){text,k:=scallop.SourceScalaBigIntCachedString(o.number);if !k{return "",false};o.stringKnown=true;return text,true},func(string)bool{return o.stringKnown})
}
func(x *IntLiteral)requireSourceIntLiteral(){if !sourceIntLiteralKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source IntLiteral owner unavailable"})}}
func(x *IntLiteral)requireOrdinaryIntLiteral(){if x.sourceIntLiteral!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source IntLiteral native numeric/equality held"})}}
