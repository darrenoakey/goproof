// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PropertyExpressions PermissionLiteral(BigInt, BigInt), selected
// ResourceDescriptions values (0,1) and (1,1). Cached source BigInt identity.
package silicon
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/silver")
type sourcePropertyPermissionLiteralWitness struct{
 self *sourcePropertyPermissionLiteralWitness
 cases *sourcePropertyPlaceholderWitness
 bigIntModule func()bool
}
func(w *sourcePropertyPermissionLiteralWitness)known()bool{return w!=nil&&w.self==w&&w.cases.known()&&w.bigIntModule!=nil}
type sourcePropertyPermissionLiteralOwner struct{
 self *PermissionLiteral;w *sourcePropertyPermissionLiteralWitness
 numerator,denominator *scallop.SourceScalaBigInt
}
func sourcePropertyPermissionLiteralNative(x *PermissionLiteral){if x!=nil&&x.sourcePermissionLiteral!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Property PermissionLiteral raw BigInt held"})}}
func sourcePropertyPermissionLiteralKnown(x *PermissionLiteral,w *sourcePropertyPermissionLiteralWitness)bool{
 if x==nil||!w.known()||x.sourcePermissionLiteral==nil||x.numerator!=nil||x.denominator!=nil{return false}
 o:=x.sourcePermissionLiteral;if o.self!=x||o.w!=w{return false}
 n,k:=scallop.SourceScalaBigIntCachedValue(o.numerator);if !k||n!=0&&n!=1{return false}
 d,k:=scallop.SourceScalaBigIntCachedValue(o.denominator);return k&&d==1
}
func sourcePropertyPermissionLiteral(numerator int32,w *sourcePropertyPermissionLiteralWitness)(*PermissionLiteral,bool){
 if !w.known()||!w.cases.module("PermissionLiteral"){return nil,false}
 if numerator!=0&&numerator!=1{return nil,false}
 // Each literal implicit Int-to-BigInt demand is independent, before
 // actual case allocation; retain the source cached objects, not math/big.
 if !w.bigIntModule(){return nil,false}
 n,k:=scallop.SourceScalaBigIntCachedInt(numerator);if !k{return nil,false}
 if !w.bigIntModule(){return nil,false}
 d,k:=scallop.SourceScalaBigIntCachedInt(1);if !k||!w.cases.class("PermissionLiteral"){return nil,false}
 x:=&PermissionLiteral{};x.sourcePermissionLiteral=&sourcePropertyPermissionLiteralOwner{self:x,w:w,numerator:n,denominator:d}
 return x,sourcePropertyPermissionLiteralKnown(x,w)
}
