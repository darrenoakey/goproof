// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original AST literal case constructor used by PropertyInterpreter:
// ordered actual module, generated defaults, case class and implicit
// BigInt superclass args. Selected default metadata only.
package silver
import "gobra-direct/viper/deps/scallop"
type ScopedSourcePropertyLiteralWitness struct{
 module, class func(string)bool
 position func(string)(Position,bool)
 info func(string)(Info,bool)
 trafo func(string)(ErrorTrafo,bool)
 bigIntModule func()bool
}
func(w *ScopedSourcePropertyLiteralWitness)known()bool{return w!=nil&&w.module!=nil&&w.class!=nil&&w.position!=nil&&w.info!=nil&&w.trafo!=nil&&w.bigIntModule!=nil}
// The actual constructor authority must be supplied by source owner;
// no native module effect inferred from an ordinary AST pointer.
func ScopedSourceNewPropertyLiteralWitness(module,class func(string)bool,position func(string)(Position,bool),info func(string)(Info,bool),trafo func(string)(ErrorTrafo,bool),bigIntModule func()bool)(*ScopedSourcePropertyLiteralWitness,bool){
 w:=&ScopedSourcePropertyLiteralWitness{module:module,class:class,position:position,info:info,trafo:trafo,bigIntModule:bigIntModule};return w,w.known()
}
type sourcePropertyLiteralOwner struct{self Exp;kind string;w *ScopedSourcePropertyLiteralWitness}
func sourcePropertyLiteralOwnerKnown(e Exp,kind string,o *sourcePropertyLiteralOwner)bool{return o!=nil&&o.self==e&&o.kind==kind&&o.w.known()}
type sourcePropertyPermOwner struct{self Exp;base *abstractConcretePermBase;numerator,denominator *scallop.SourceScalaBigInt;w *ScopedSourcePropertyLiteralWitness}
func ScopedSourcePropertyLiteralKnown(e Exp,kind string)bool{
 if !sourcePureFunctionNodeOwned(e){return false}
 switch x:=e.(type){
 case *TrueLit:return kind=="TrueLit"&&sourcePropertyLiteralOwnerKnown(x,kind,x.sourcePropertyLiteral)&&x.value&&x.pos==NoPosition&&x.info==NoInfo&&x.errT==NoTrafos
 case *FalseLit:return kind=="FalseLit"&&sourcePropertyLiteralOwnerKnown(x,kind,x.sourcePropertyLiteral)&&!x.value&&x.pos==NoPosition&&x.info==NoInfo&&x.errT==NoTrafos
 case *NullLit:return kind=="NullLit"&&sourcePropertyLiteralOwnerKnown(x,kind,x.sourcePropertyLiteral)&&x.pos==NoPosition&&x.info==NoInfo&&x.errT==NoTrafos
 case *NoPerm:return kind=="NoPerm"&&sourcePropertyPermKnown(e,&x.abstractConcretePermBase,0)
 case *FullPerm:return kind=="FullPerm"&&sourcePropertyPermKnown(e,&x.abstractConcretePermBase,1)
 }
 return false
}
func sourcePropertyPermKnown(e Exp,b *abstractConcretePermBase,value int32)bool{
 if b==nil||b.sourcePropertyPerm==nil{return false};o:=b.sourcePropertyPerm
 if o.self!=e||o.base!=b||b.Self()!=e||!o.w.known()||b.pos!=NoPosition||b.info!=NoInfo||b.errT!=NoTrafos||b.numerator!=nil||b.denominator!=nil{return false}
 n,k:=scallop.SourceScalaBigIntCachedValue(o.numerator);if !k||n!=value{return false};d,k:=scallop.SourceScalaBigIntCachedValue(o.denominator);return k&&d==1
}
func ScopedSourceNewPropertyLiteral(kind string,w *ScopedSourcePropertyLiteralWitness)(Exp,bool){
 if !w.known(){return nil,false}
 switch kind{case "TrueLit","FalseLit","NullLit","NoPerm","FullPerm":default:return nil,false}
 if !w.module(kind){return nil,false}
 p,k:=w.position(kind);if !k||p!=NoPosition{return nil,false}
 info,k:=w.info(kind);if !k||info!=NoInfo{return nil,false}
 tr,k:=w.trafo(kind);if !k||tr!=NoTrafos||!w.class(kind){return nil,false}
 var exp Exp
 switch kind{
 case "TrueLit":x:=NewTrueLit(p,info,tr);x.sourcePropertyLiteral=&sourcePropertyLiteralOwner{self:x,kind:kind,w:w};exp=x
 case "FalseLit":x:=NewFalseLit(p,info,tr);x.sourcePropertyLiteral=&sourcePropertyLiteralOwner{self:x,kind:kind,w:w};exp=x
 case "NullLit":x:=NewNullLit(p,info,tr);x.sourcePropertyLiteral=&sourcePropertyLiteralOwner{self:x,kind:kind,w:w};exp=x
 default:
  // Original implicit BigInt conversions before the concrete superclass
  // constructor. Same cached Int references, no native BigInt fallback.
  num:=int32(0);if kind=="FullPerm"{num=1}
  if !w.bigIntModule(){return nil,false};n,k:=scallop.SourceScalaBigIntCachedInt(num);if !k{return nil,false}
  if !w.bigIntModule(){return nil,false};den,k:=scallop.SourceScalaBigIntCachedInt(1);if !k{return nil,false}
  var base *abstractConcretePermBase
  if kind=="NoPerm"{x:=&NoPerm{};exp=x;base=&x.abstractConcretePermBase}else{x:=&FullPerm{};exp=x;base=&x.abstractConcretePermBase}
  base.pos,base.info,base.errT=p,info,tr;base.InitSelf(exp);base.sourceInitSimplified(exp)
  base.sourcePropertyPerm=&sourcePropertyPermOwner{self:exp,base:base,numerator:n,denominator:den,w:w}
 }
 return exp,ScopedSourcePropertyLiteralKnown(exp,kind)
}

// Technical same exact actual source constructor authority across
// PropertyInterpreter's retained five independent literal occurrences.
func ScopedSourcePropertyLiteralKnownFor(e Exp,kind string,w *ScopedSourcePropertyLiteralWitness)bool{
 if !w.known()||!ScopedSourcePropertyLiteralKnown(e,kind){return false}
 switch x:=e.(type){
 case *TrueLit:return x.sourcePropertyLiteral.w==w
 case *FalseLit:return x.sourcePropertyLiteral.w==w
 case *NullLit:return x.sourcePropertyLiteral.w==w
 case *NoPerm:return x.sourcePropertyPerm.w==w
 case *FullPerm:return x.sourcePropertyPerm.w==w
 }
 return false
}
