// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Terms.NoPerm/FullPerm stable modules, Rational.zero/one
// before inherited Permissions eager sort, actual retained Lazy String.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/scalavalue")
type sourcePermissionLiteralWitness struct{
 self *sourcePermissionLiteralWitness
 rational *silver.ScopedSourceRationalModuleWitness
 sorts *sourceAtomicSortModuleWitness
 access func(string,PermLiteral)(first,known bool)
}
func(w *sourcePermissionLiteralWitness)known()bool{return w!=nil&&w.self==w&&w.rational.Known()&&w.sorts!=nil&&w.sorts.self==w.sorts&&w.access!=nil}
type sourcePermissionLiteralOwner struct{
 self PermLiteral;base *permLiteralBase;w *sourcePermissionLiteralWitness
 literal *silver.Common_Rational;sort Sort;name,text string
 lazy rt.Lazy[string];stringKnown bool
}
func sourcePermissionLiteralFields(t Term)(*sourcePermissionLiteralOwner,bool){
 var b *permLiteralBase;name,text:="NoPerm","Z"
 switch x:=t.(type){case *NoPermT:if x==nil||x!=NoPerm||x.Self()!=x{return nil,false};b=&x.permLiteralBase
 case *FullPermT:if x==nil||x!=FullPerm||x.Self()!=x{return nil,false};b=&x.permLiteralBase;name,text="FullPerm","W"
 default:return nil,false}
 o:=b.sourcePerm;return o,o!=nil&&o.self==t&&o.base==b&&o.w.known()&&silver.ScopedSourceRationalKnown(o.literal)&&o.sort==Perm&&sourceAtomicSortKnown(o.sort)&&o.name==name&&o.text==text&&!b.sourceNativePerm
}
func sourcePermissionLiteralKnown(t Term)bool{_,k:=sourcePermissionLiteralFields(t);return k}
func sourcePermissionLiteral(w *sourcePermissionLiteralWitness,full bool)(PermLiteral,bool){
 if !w.known(){return nil,false};var t PermLiteral;var b *permLiteralBase;name,text:="NoPerm","Z"
 if full{t=FullPerm;b=&FullPerm.permLiteralBase;name,text="FullPerm","W"}else{t=NoPerm;b=&NoPerm.permLiteralBase}
 first,k:=w.access(name,t);if !k{return nil,false}
 if first{
  if b.sourceNativePerm||b.sourcePerm!=nil{return nil,false}
  // Original parent constructor argument Rational.one/zero before
  // Permissions trait's eager val sort = sorts.Perm.
  r,k:=silver.ScopedSourceRationalZeroOne(w.rational,full);if !k{return nil,false}
  sort,k:=sourceAtomicSort("Perm",w.sorts);if !k{return nil,false}
  b.sourcePerm=&sourcePermissionLiteralOwner{self:t,base:b,w:w,literal:r,sort:sort,name:name,text:text}
 }
 o,k:=sourcePermissionLiteralFields(t);return t,k&&o.w==w
}
func sourcePermissionLiteralString(t Term)(string,bool){
 o,k:=sourcePermissionLiteralFields(t);if !k{return "",false};return o.lazy.GetQualified(func()(string,bool){o.stringKnown=true;return o.text,true},func(string)bool{return o.stringKnown})
}
func sourcePermissionLiteralHash(t Term)(uint32,bool){o,k:=sourcePermissionLiteralFields(t);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(o.name)}
func sourcePermissionLiteralNativeGuard(b *permLiteralBase){if b.sourcePerm!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source permission native operation held"})};b.sourceNativePerm=true}
