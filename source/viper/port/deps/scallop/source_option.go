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
// Scallop 4.0.4 ScallopOption.scala and ScallopOptionBase.scala:
// actual lazy function/name/value/supplied demand and selected Option transforms.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
// Actual descriptor type is sealed to this source package. Its concrete
// Scallop CliOption producer and actual configuration caller are separate.
type sourceCliDescriptor interface{sourceCliDescriptorKnown()bool}
type sourceScallopValueFn[A any]func(string)(sourceoption.Option[A],bool)
type sourceScallopSuppliedFn func(string)(bool,bool)
type sourceScallopOption[A any]struct{
 self *sourceScallopOption[A]
 name func()(string,bool)
 descriptor sourceoption.Option[sourceCliDescriptor]
 transformCount int32
 makeFn func()sourceScallopValueFn[A]
 makeSupplied func()sourceScallopSuppliedFn
 fn rt.Lazy[sourceScallopValueFn[A]]
 supplied rt.Lazy[sourceScallopSuppliedFn]
 value rt.Lazy[sourceoption.Option[A]]
}
func newSourceScallopOption[A any](name func()(string,bool),descriptor sourceoption.Option[sourceCliDescriptor],count int32,makeFn func()sourceScallopValueFn[A],makeSupplied func()sourceScallopSuppliedFn)(*sourceScallopOption[A],bool){
 if name==nil||!descriptor.Known(){return nil,false}
 if descriptor.IsDefined(){d:=descriptor.Get();if d==nil||!d.sourceCliDescriptorKnown(){return nil,false}}
 if makeFn==nil{makeFn=func()sourceScallopValueFn[A]{return func(string)(sourceoption.Option[A],bool){return sourceoption.None[A](),true}}}
 if makeSupplied==nil{makeSupplied=func()sourceScallopSuppliedFn{return func(string)(bool,bool){return false,true}}}
 o:=&sourceScallopOption[A]{name:name,descriptor:descriptor,transformCount:count,makeFn:makeFn,makeSupplied:makeSupplied};o.self=o;return o,true
}
func(o *sourceScallopOption[A])known()bool{return o!=nil&&o.self==o&&o.name!=nil&&o.descriptor.Known()&&(!o.descriptor.IsDefined()||(o.descriptor.Get()!=nil&&o.descriptor.Get().sourceCliDescriptorKnown()))&&o.makeFn!=nil&&o.makeSupplied!=nil}
func(o *sourceScallopOption[A])Name()(string,bool){if !o.known(){return "",false};return o.name()}
func(o *sourceScallopOption[A])valueFn()(sourceScallopValueFn[A],bool){
 if !o.known(){return nil,false}
 return o.fn.GetQualified(func()(sourceScallopValueFn[A],bool){f:=o.makeFn();return f,f!=nil},func(f sourceScallopValueFn[A])bool{return f!=nil})
}
func(o *sourceScallopOption[A])suppliedFn()(sourceScallopSuppliedFn,bool){
 if !o.known(){return nil,false}
 return o.supplied.GetQualified(func()(sourceScallopSuppliedFn,bool){f:=o.makeSupplied();return f,f!=nil},func(f sourceScallopSuppliedFn)bool{return f!=nil})
}
func(o *sourceScallopOption[A])ToOption()(sourceoption.Option[A],bool){
 if !o.known(){return sourceoption.Option[A]{},false}
 // Original private lazy value = fn(name): function before name.
 return o.value.GetQualified(func()(sourceoption.Option[A],bool){
    f,k:=o.valueFn();if !k{return sourceoption.Option[A]{},false}
    name,k:=o.Name();if !k{return sourceoption.Option[A]{},false}
    v,k:=f(name);return v,k&&v.Known()
 },func(v sourceoption.Option[A])bool{return v.Known()})
}
func(o *sourceScallopOption[A])Get()(sourceoption.Option[A],bool){return o.ToOption()}
func(o *sourceScallopOption[A])Apply()(A,bool){
 var no A
 v,k:=o.ToOption();if !k{return no,false}
 // None.get original exception, not a fabricated default.
 return v.Get(),true
}
func(o *sourceScallopOption[A])GetOrElse(defaultValue func()(A,bool))(A,bool){
 var no A
 v,k:=o.ToOption();if !k{return no,false}
 if v.IsDefined(){return v.Get(),true}
 if defaultValue==nil{return no,false};return defaultValue()
}
func(o *sourceScallopOption[A])IsSupplied()(bool,bool){
 f,k:=o.suppliedFn();if !k{return false,false}
 name,k:=o.Name();if !k{return false,false};return f(name)
}
func(o *sourceScallopOption[A])IsDefined()(bool,bool){v,k:=o.ToOption();return k&&v.IsDefined(),k}
func(o *sourceScallopOption[A])IsEmpty()(bool,bool){v,k:=o.IsDefined();return !v,k}
// mapResult retains actual cliOption and captures opt.fn lazily (not
// opt.value), increments original wrapping Scala Int.
func sourceScallopMapResult[A,B any](o *sourceScallopOption[A],transform func(sourceoption.Option[A])(sourceoption.Option[B],bool))(*sourceScallopOption[B],bool){
 if !o.known()||transform==nil{return nil,false}
 return newSourceScallopOption(o.Name,o.descriptor,o.transformCount+1,func()sourceScallopValueFn[B]{
    fn,k:=o.valueFn();if !k{return nil}
    return func(name string)(sourceoption.Option[B],bool){v,k:=fn(name);if !k||!v.Known(){return sourceoption.Option[B]{},false};return transform(v)}
 },func()sourceScallopSuppliedFn{f,k:=o.suppliedFn();if !k{return nil};return f})
}
func sourceScallopMap[A,B any](o *sourceScallopOption[A],fn func(A)(B,bool))(*sourceScallopOption[B],bool){
 if fn==nil{return nil,false}
 return sourceScallopMapResult(o,func(v sourceoption.Option[A])(sourceoption.Option[B],bool){
    if v.IsEmpty(){return sourceoption.None[B](),true}
    b,k:=fn(v.Get());if !k{return sourceoption.Option[B]{},false};return sourceoption.Some(b),true
 })
}
func sourceScallopFilter[A any](o *sourceScallopOption[A],pred func(A)(bool,bool))(*sourceScallopOption[A],bool){
 if pred==nil{return nil,false}
 return sourceScallopMapResult(o,func(v sourceoption.Option[A])(sourceoption.Option[A],bool){
    if v.IsEmpty(){return v,true}
    pass,k:=pred(v.Get());if !k{return sourceoption.Option[A]{},false};if pass{return v,true};return sourceoption.None[A](),true
 })
}
func sourceScallopFilterNot[A any](o *sourceScallopOption[A],pred func(A)(bool,bool))(*sourceScallopOption[A],bool){
 if pred==nil{return nil,false}
 return sourceScallopMapResult(o,func(v sourceoption.Option[A])(sourceoption.Option[A],bool){
    if v.IsEmpty(){return v,true}
    pass,k:=pred(v.Get());if !k{return sourceoption.Option[A]{},false};if !pass{return v,true};return sourceoption.None[A](),true
 })
}
func sourceScallopFlatMap[A,B any](o *sourceScallopOption[A],fn func(A)(*sourceScallopOption[B],bool))(*sourceScallopOption[B],bool){
 if fn==nil{return nil,false}
 return sourceScallopMapResult(o,func(v sourceoption.Option[A])(sourceoption.Option[B],bool){
    if v.IsEmpty(){return sourceoption.None[B](),true}
    b,k:=fn(v.Get());if !k{return sourceoption.Option[B]{},false};return b.ToOption()
 })
}
func sourceScallopOrElse[A any](o *sourceScallopOption[A],alternative func()(sourceoption.Option[A],bool))(*sourceScallopOption[A],bool){
 if alternative==nil{return nil,false}
 return sourceScallopMapResult(o,func(v sourceoption.Option[A])(sourceoption.Option[A],bool){if v.IsDefined(){return v,true};return alternative()})
}
func(o *sourceScallopOption[A])Foreach(f func(A)bool)bool{
 if f==nil{return false}
 v,k:=o.ToOption();if !k{return false};if v.IsDefined(){return f(v.Get())};return true
}
// Whole selected source Option value/admission and explicit transform
// methods above. PF.collect, WithFilter and widened orElse, string
// formatter, descriptor and actual caller are still separate.
