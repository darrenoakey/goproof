// Copyright (C) 2012 Platon Pronko and Chris Hodapp
//
// Permission is hereby granted, free of charge, to any person obtaining a copy of
//  this software and associated documentation files (the "Software"), to deal in
//  the Software without restriction, including without limitation the rights to
//  use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies 
// of the Software, and to permit persons to whom the Software is furnished to do
//  so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all 
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR 
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, 
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE 
// UTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
// WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN 
// CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
// Scallop source-only typed root binding for actual translated caller.
// It cannot wrap native options/configs or standalone converter prefixes.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
type SourceScallopOption[A any]=sourceScallopOption[A]
type SourceScallopConverter[A any]=sourceScallopConverter[A]
type SourceScallopConcreteEffects=sourceScallopConcreteEffects
type SourceScallopJavaConstructorCallbacks[F,P,U,R any]=sourceScallopJavaConstructorCallbacks[F,P,U,R]
type SourceScallopDurationModule=sourceScallopDurationModule
type SourceScallopTimeUnit=sourceScallopTimeUnit
type SourceScallopPackageConverters[F,P,U,R any]=sourceScallopPackageConverters[F,P,U,R]
func SourceScallopPackageModule[F,P,U,R any](ctor SourceScallopJavaConstructorCallbacks[F,P,U,R],durationModule func()(*SourceScallopDurationModule,bool))(*SourceScallopPackageConverters[F,P,U,R],bool){
 return sourceScallopPackageModuleValue(ctor,durationModule)
}
func NewSourceScallopConcreteEffects(colorOverride func()(sourceoption.Option[bool],bool),consoleDefined func()(bool,bool),printErrorLine func(string)bool,exit func(int32)bool)(SourceScallopConcreteEffects,bool){
 e:=SourceScallopConcreteEffects{colorOverride:colorOverride,consoleDefined:consoleDefined,printErrorLine:printErrorLine,exit:exit}
 return e,sourceScallopConcreteEffectsKnown(e)
}
func NewSourceScallopJavaConstructorCallbacks[F,P,U,R any](file func(string)(F,bool),path func(string)(P,bool),url func(string)(U,bool),uri func(string)(R,bool))SourceScallopJavaConstructorCallbacks[F,P,U,R]{
 return SourceScallopJavaConstructorCallbacks[F,P,U,R]{newFile:file,getPath:path,newURL:url,newURI:uri}
}
type SourceScallopRoot struct{
 self *SourceScallopRoot
 config *sourceScallopConfig
 module func()(*sourceScallopConverter[bool],*sourceScallopConverter[string],bool)
 directConfigIntModule func()(*sourceScallopConverter[int32],bool)
 directConfigStringPropsModule func()(*sourceScallopConverter[scalachamp.Map[string,string]],bool)
}
func NewSourceScallopRoot[F,P,U,R any](args sourcewriterlist.List[string],effects SourceScallopConcreteEffects,module func()(*SourceScallopPackageConverters[F,P,U,R],bool))(*SourceScallopRoot,bool){
 if module==nil{return nil,false}
 // Concrete root construction includes original base + final body.
 c,known:=newSourceScallopConcreteConfig(args,sourcewriterlist.Nil[string](),effects);if !known{return nil,false}
 // Package object first demand remains inside original implicit converter getter.
 r:=&SourceScallopRoot{config:c,module:func()(*sourceScallopConverter[bool],*sourceScallopConverter[string],bool){p,known:=module();if !known||p==nil{return nil,nil,false};return p.selectedFlagString()}};r.directConfigIntModule=func()(*sourceScallopConverter[int32],bool){p,known:=module();if !known||p==nil{return nil,false};return p.sourceDirectConfigIntConverter()}
 r.directConfigStringPropsModule=func()(*sourceScallopConverter[scalachamp.Map[string,string]],bool){p,known:=module();if !known||p==nil{return nil,false};return p.sourceDirectConfigStringPropsConverter()}
 r.self=r;return r,true
}
func(r *SourceScallopRoot)Known()bool{return r!=nil&&r.self==r&&r.config.known()&&r.module!=nil}
func(r *SourceScallopRoot)BoolConverter()(*SourceScallopConverter[bool],bool){if !r.Known(){return nil,false};flag,_,known:=r.module();return flag,known}
func(r *SourceScallopRoot)StringConverter()(*SourceScallopConverter[string],bool){if !r.Known(){return nil,false};_,text,known:=r.module();return text,known}
func SourceScallopSingleConverter[A any](conv func(string)(A,bool))(*SourceScallopConverter[A],bool){
 return sourceScallopSingleArgConverter(sourceScallopConversion[A](conv),sourceScallopEmptyHandler[A]())
}
func SourceScallopExplicitOption[A any](r *SourceScallopRoot,name string,short uint16,descr string,defaultValue func()(sourceoption.Option[A],bool),validate func(A)(bool,bool),required bool,argName string,hidden,noshort bool,conv *SourceScallopConverter[A])(*SourceScallopOption[A],bool){
 if !r.Known(){return nil,false}
 return sourceScallopExplicitOpt(r.config,name,short,descr,defaultValue,validate,required,argName,hidden,noshort,conv,r.BoolConverter)
}
func SourceScallopExplicitTrailing[A any](r *SourceScallopRoot,name,descr string,validate func(A)(bool,bool),required bool,defaultValue func()(sourceoption.Option[A],bool),hidden bool,conv *SourceScallopConverter[A])(*SourceScallopOption[A],bool){
 if !r.Known(){return nil,false}
 return sourceScallopExplicitTrailArg(r.config,name,descr,validate,required,defaultValue,hidden,conv,r.BoolConverter)
}
type SourceScallopValidationResult=sourceScallopValidationResult
func SourceScallopValidationRight()*SourceScallopValidationResult{return &sourceScallopValidationResult{right:true}}
func SourceScallopValidationLeft(message string)*SourceScallopValidationResult{return &sourceScallopValidationResult{message:message}}
func SourceScallopValidate2[A,B any](r *SourceScallopRoot,a *SourceScallopOption[A],b *SourceScallopOption[B],fn func(sourceoption.Option[A],sourceoption.Option[B])(*SourceScallopValidationResult,bool))bool{
 if !r.Known(){return false};return sourceScallopValidateOpt2(r.config,a,b,fn)
}

// Actual ScallopConfBase.banner(b) -> editBuilder(_.banner(b))
// -> Scallop.copy(bann=Some(b)), fresh root builder and same other fields.
func(r *SourceScallopRoot)Banner(b string)bool{
 if !r.Known(){return false}
 return r.config.editBuilder(func(old *sourceScallopBuilder)(*sourceScallopBuilder,bool){
  fields:=old.f;fields.bann=sourceoption.Some(b)
  return sourceNewScallopBuilder(fields)
 })
}
