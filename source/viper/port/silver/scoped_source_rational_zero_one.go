// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Common.Rational singleton eager zero/one, selected actual
// Scala BigInt cached 0/1 normalization branch; no math/big substitute.
package silver
import "gobra-direct/viper/deps/scallop"
type ScopedSourceRationalModuleWitness struct{
 self *ScopedSourceRationalModuleWitness
 access func()(first,known bool)
 class func()bool
 module *sourceRationalModuleOwner
}
type sourceRationalModuleOwner struct{self *sourceRationalModuleOwner;w *ScopedSourceRationalModuleWitness;zero,one *Common_Rational}
var sourceRationalActualModule *sourceRationalModuleOwner
type sourceRationalOwner struct{self *Common_Rational;n,d,g,numerator,denominator *scallop.SourceScalaBigInt;stringKnown bool}
func NewScopedSourceRationalModuleWitness(access func()(bool,bool),class func()bool)(*ScopedSourceRationalModuleWitness,bool){
 if access==nil||class==nil{return nil,false};w:=&ScopedSourceRationalModuleWitness{access:access,class:class};w.self=w;return w,true
}
func(w *ScopedSourceRationalModuleWitness)Known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.class!=nil}
func ScopedSourceRationalKnown(r *Common_Rational)bool{
 if r==nil||r.sourceRational==nil||r.n!=nil||r.d!=nil||r.g!=nil||r.numerator!=nil||r.denominator!=nil{return false};o:=r.sourceRational
 if o.self!=r{return false};n,k:=scallop.SourceScalaBigIntCachedValue(o.n);if !k||n<0||n>1{return false};d,k:=scallop.SourceScalaBigIntCachedValue(o.d);if !k||d!=1{return false}
 g,k:=scallop.SourceScalaBigIntCachedValue(o.g);if !k||g!=1{return false};numer,k:=scallop.SourceScalaBigIntCachedValue(o.numerator);if !k||numer!=n{return false};denom,k:=scallop.SourceScalaBigIntCachedValue(o.denominator);return k&&denom==1
}
func(r *Common_Rational)requireOrdinarySourceRational(){if r!=nil&&r.sourceRational!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Rational raw arithmetic/fields held"})}}
func sourceRationalConstruct(n,d *scallop.SourceScalaBigInt,w *ScopedSourceRationalModuleWitness)(*Common_Rational,bool){
 if !w.Known()||!w.class(){return nil,false}
 // Original class primary first, require denominator!=0 then gcd.
 r:=&Common_Rational{};o:=&sourceRationalOwner{self:r,n:n,d:d}
 nn,k:=scallop.SourceScalaBigIntCachedValue(n);if !k||nn<0||nn>1{return nil,false};dd,k:=scallop.SourceScalaBigIntCachedValue(d);if !k||dd!=1{return nil,false}
 if nn==0{o.g=d}else{
  // Actual BigInt.longGcd(1,1): trailing zeros=0 both, both odd
  // already equal so original loop skipped and cached Long result.
  o.g,k=scallop.SourceScalaBigIntCachedInt(1);if !k{return nil,false}
 }
 // Original n/g (cached Long branch), then d.signum, implicit
 // Int BigInt cache and multiplication fast path.
 quotient,k:=scallop.SourceScalaBigIntCachedInt(nn);if !k{return nil,false}
 sign,k:=scallop.SourceScalaBigIntCachedInt(dd);if !k{return nil,false}
 q,k:=scallop.SourceScalaBigIntCachedValue(quotient);if !k{return nil,false};sg,k:=scallop.SourceScalaBigIntCachedValue(sign);if !k{return nil,false}
 o.numerator,k=scallop.SourceScalaBigIntCachedInt(q*sg);if !k{return nil,false}
 // d.abs returns same positive d; independent /g cached result.
 o.denominator,k=scallop.SourceScalaBigIntCachedInt(dd);if !k{return nil,false}
 r.sourceRational=o;return r,ScopedSourceRationalKnown(r)
}
func ScopedSourceRationalZeroOne(w *ScopedSourceRationalModuleWitness,one bool)(*Common_Rational,bool){
 if !w.Known(){return nil,false};first,k:=w.access();if !k{return nil,false}
 if first{
  if w.module!=nil||sourceRationalActualModule!=nil{return nil,false}
  o:=&sourceRationalModuleOwner{w:w};o.self=o
  // Original zero and one each separate companion apply: implicit
  // cached BigInt n then d, followed by actual new Rational.
  n,k:=scallop.SourceScalaBigIntCachedInt(0);if !k{return nil,false};d,k:=scallop.SourceScalaBigIntCachedInt(1);if !k{return nil,false}
  o.zero,k=sourceRationalConstruct(n,d,w);if !k{return nil,false}
  n,k=scallop.SourceScalaBigIntCachedInt(1);if !k{return nil,false};d,k=scallop.SourceScalaBigIntCachedInt(1);if !k{return nil,false}
  o.one,k=sourceRationalConstruct(n,d,w);if !k{return nil,false}
  w.module=o;sourceRationalActualModule=o
 }
 o:=w.module;if o==nil||o!=sourceRationalActualModule||o.self!=o||o.w!=w||!ScopedSourceRationalKnown(o.zero)||!ScopedSourceRationalKnown(o.one){return nil,false}
 if one{return o.one,true};return o.zero,true
}
func ScopedSourceRationalString(r *Common_Rational)(string,bool){
 if !ScopedSourceRationalKnown(r){return "",false};o:=r.sourceRational
 return r.str.GetQualified(func()(string,bool){numer,denom:=o.numerator,o.denominator;n,k:=scallop.SourceScalaBigIntCachedString(numer);if !k{return "",false};d,k:=scallop.SourceScalaBigIntCachedString(denom);if !k{return "",false};o.stringKnown=true;return n+"/"+d,true},func(string)bool{return o.stringKnown})
}
