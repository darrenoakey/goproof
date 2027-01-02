// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PropertyExpressions case classes ChunkVariable, This and True.
// Selected literal names and successful require; actual provider effects held.
package silicon
import "gobra-direct/viper/silver"

type sourcePropertyPlaceholderWitness struct{
 self *sourcePropertyPlaceholderWitness
 module,class func(string)bool
 predef func()bool
}
func(w *sourcePropertyPlaceholderWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.class!=nil&&w.predef!=nil}
type sourcePropertyPlaceholderOwner struct{self any;w *sourcePropertyPlaceholderWitness;kind,name string}
func sourcePropertyPlaceholderNative(o *sourcePropertyPlaceholderOwner){if o!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected PropertyExpression native product held"})}}
func sourcePropertyPlaceholderKnown(x any,w *sourcePropertyPlaceholderWitness)bool{
 if !w.known(){return false}
 var o *sourcePropertyPlaceholderOwner
 switch actual:=x.(type){
 case *ChunkVariable:if actual==nil||actual.name!="c1"&&actual.name!="c2"{return false};o=actual.sourcePlaceholder;if o==nil||o.kind!="ChunkVariable"||o.name!=actual.name{return false}
 case *This:if actual==nil{return false};o=actual.sourcePlaceholder;if o==nil||o.kind!="This"||o.name!="this"{return false}
 case *True:if actual==nil{return false};o=actual.sourcePlaceholder;if o==nil||o.kind!="True"||o.name!=""{return false}
 default:return false
 }
 return o.self==x&&o.w==w
}
func sourcePropertyChunkVariable(name string,w *sourcePropertyPlaceholderWitness)(*ChunkVariable,bool){
 // Original generated companion receiver, literal name, fresh class.
 if !w.known()||!w.module("ChunkVariable"){return nil,false}
 if name!="c1"&&name!="c2"||!w.class("ChunkVariable"){return nil,false}
 x:=&ChunkVariable{name:name}
 // Original Predef.require(name != "this") succeeds; no failure body.
 if !w.predef()||x.name=="this"{return nil,false}
 x.sourcePlaceholder=&sourcePropertyPlaceholderOwner{self:x,w:w,kind:"ChunkVariable",name:name}
 return x,sourcePropertyPlaceholderKnown(x,w)
}
func sourcePropertyThis(w *sourcePropertyPlaceholderWitness)(*This,bool){
 if !w.known()||!w.module("This")||!w.class("This"){return nil,false}
 x:=&This{};x.sourcePlaceholder=&sourcePropertyPlaceholderOwner{self:x,w:w,kind:"This",name:"this"}
 return x,sourcePropertyPlaceholderKnown(x,w)
}
func sourcePropertyTrue(w *sourcePropertyPlaceholderWitness)(*True,bool){
 if !w.known()||!w.module("True")||!w.class("True"){return nil,false}
 x:=&True{};x.sourcePlaceholder=&sourcePropertyPlaceholderOwner{self:x,w:w,kind:"True"}
 return x,sourcePropertyPlaceholderKnown(x,w)
}
