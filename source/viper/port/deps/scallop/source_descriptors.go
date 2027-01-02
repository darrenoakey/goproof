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
// Scallop 4.0.4 CliOptions.scala: actual selected SimpleOption and
// TrailingArgsOption source primary fields and name-derived lists.
package scallop
import("unicode/utf8";"unicode/utf16";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
// Selected erased CliOption access through retained concrete descriptor.
type sourceScallopDescriptor interface{
 sourceCliDescriptor
 nameValue()string
 positional()bool
 longNames()sourcewriterlist.List[string]
 shortNames()(sourcewriterlist.List[uint16],bool)
 requiredShortNames()sourcewriterlist.List[uint16]
 requiredValue()bool
 argumentType()*sourceScallopArgType
 parseErased(sourceScallopCallList)(sourceScallopErasedParseResult,bool)
 defaultErased()(sourceoption.Option[any],bool)
 validateErased(any)(bool,bool)
 explicitShort()sourceoption.Option[uint16]
}
type sourceScallopSimpleOption[A any]struct{
 self *sourceScallopSimpleOption[A]
 name string
 short sourceoption.Option[uint16]
 descr string
 required bool
 converter *sourceScallopConverter[A]
 defaultValue func()(sourceoption.Option[A],bool)
 validator func(A)(bool,bool)
 argName string
 hidden,noshort bool
}
func newSourceScallopSimpleOption[A any](name string,short sourceoption.Option[uint16],descr string,required bool,converter *sourceScallopConverter[A],defaultValue func()(sourceoption.Option[A],bool),validator func(A)(bool,bool),argName string,hidden,noshort bool)(*sourceScallopSimpleOption[A],bool){
 if !utf8.ValidString(name)||!utf8.ValidString(descr)||!utf8.ValidString(argName)||!short.Known()||!converter.known()||defaultValue==nil||validator==nil{return nil,false}
 d:=&sourceScallopSimpleOption[A]{name:name,short:short,descr:descr,required:required,converter:converter,defaultValue:defaultValue,validator:validator,argName:argName,hidden:hidden,noshort:noshort};d.self=d;return d,true
}
func(d *sourceScallopSimpleOption[A])sourceCliDescriptorKnown()bool{return d!=nil&&d.self==d&&utf8.ValidString(d.name)&&utf8.ValidString(d.descr)&&utf8.ValidString(d.argName)&&d.short.Known()&&d.converter.known()&&d.defaultValue!=nil&&d.validator!=nil}
func(d *sourceScallopSimpleOption[A])nameValue()string{return d.name}
func(d *sourceScallopSimpleOption[A])positional()bool{return false}
func(d *sourceScallopSimpleOption[A])longNames()sourcewriterlist.List[string]{return sourcewriterlist.Literal(d.name)}
func(d *sourceScallopSimpleOption[A])requiredValue()bool{return d.required}
func(d *sourceScallopSimpleOption[A])argumentType()*sourceScallopArgType{return d.converter.argType}
func(d *sourceScallopSimpleOption[A])shortNames()(sourcewriterlist.List[uint16],bool){
 if !d.sourceCliDescriptorKnown(){return sourcewriterlist.List[uint16]{},false}
 if d.noshort{return sourcewriterlist.Nil[uint16](),true}
 // Original short.getOrElse(name.head), actual char is one UTF16 unit.
 if d.short.IsDefined(){return sourcewriterlist.Literal(d.short.Get()),true}
 units:=utf16.Encode([]rune(d.name));if len(units)==0{return sourcewriterlist.List[uint16]{},false}
 return sourcewriterlist.Literal(units[0]),true
}
func(d *sourceScallopSimpleOption[A])requiredShortNames()sourcewriterlist.List[uint16]{
 if d.noshort||d.short.IsEmpty(){return sourcewriterlist.Nil[uint16]()}
 return sourcewriterlist.Literal(d.short.Get())
}
type sourceScallopTrailingOption[A any]struct{
 self *sourceScallopTrailingOption[A]
 name string
 required bool
 descr string
 converter *sourceScallopConverter[A]
 validator func(A)(bool,bool)
 defaultValue func()(sourceoption.Option[A],bool)
 hidden bool
}
func newSourceScallopTrailingOption[A any](name string,required bool,descr string,converter *sourceScallopConverter[A],validator func(A)(bool,bool),defaultValue func()(sourceoption.Option[A],bool),hidden bool)(*sourceScallopTrailingOption[A],bool){
 if !utf8.ValidString(name)||!utf8.ValidString(descr)||!converter.known()||validator==nil||defaultValue==nil{return nil,false}
 d:=&sourceScallopTrailingOption[A]{name:name,required:required,descr:descr,converter:converter,validator:validator,defaultValue:defaultValue,hidden:hidden};d.self=d;return d,true
}
func(d *sourceScallopTrailingOption[A])sourceCliDescriptorKnown()bool{return d!=nil&&d.self==d&&utf8.ValidString(d.name)&&utf8.ValidString(d.descr)&&d.converter.known()&&d.validator!=nil&&d.defaultValue!=nil}
func(d *sourceScallopTrailingOption[A])nameValue()string{return d.name}
func(d *sourceScallopTrailingOption[A])positional()bool{return true}
func(d *sourceScallopTrailingOption[A])longNames()sourcewriterlist.List[string]{return sourcewriterlist.Nil[string]()}
func(d *sourceScallopTrailingOption[A])shortNames()(sourcewriterlist.List[uint16],bool){return sourcewriterlist.Nil[uint16](),d.sourceCliDescriptorKnown()}
func(d *sourceScallopTrailingOption[A])requiredShortNames()sourcewriterlist.List[uint16]{return sourcewriterlist.Nil[uint16]()}
func(d *sourceScallopTrailingOption[A])requiredValue()bool{return d.required}
func(d *sourceScallopTrailingOption[A])argumentType()*sourceScallopArgType{return d.converter.argType}
// Original ScallopConfBase opt/trailArg defaultA for actual flag
// converter: default demand then fresh Some(true) comparison; fresh
// Boolean Some for the selected result. Caller must prove flag identity.
func sourceScallopFlagDefault(defaultValue func()(sourceoption.Option[bool],bool))func()(sourceoption.Option[bool],bool){
 return func()(sourceoption.Option[bool],bool){
    if defaultValue==nil{return sourceoption.Option[bool]{},false}
    value,k:=defaultValue();if !k||!value.Known(){return sourceoption.Option[bool]{},false}
    expected:=sourceoption.Some(true)
    pass:=sourceoption.Same(value,expected)||value.IsDefined()&&value.Get()==expected.Get()
    return sourceoption.Some(pass),true
 }
}
// Original argLine/helpInfo, descriptor equality/copy/hash and other
// option classes are separate. No arbitrary native descriptor promotion.

// Scala CliOption erases converter A; the actual Either and successful
// Option[A] owners remain retained across this typed source boundary.
type sourceScallopErasedParseResult interface{
 isRight()bool
 leftMessage()(string,bool)
 erasedValue()(sourceoption.Option[any],bool)
}
func(r *sourceScallopParseResult[A])isRight()bool{return r.known()&&r.right}
func(r *sourceScallopParseResult[A])erasedValue()(sourceoption.Option[any],bool){
 if !r.known()||!r.right{return sourceoption.Option[any]{},false}
 return sourceoption.CovariantView[A,any](r.value)
}
func(d *sourceScallopSimpleOption[A])parseErased(args sourceScallopCallList)(sourceScallopErasedParseResult,bool){
 if !d.sourceCliDescriptorKnown(){return nil,false}
 r,known:=d.converter.parseCached(args);if !known{return nil,false};return r,true
}
func(d *sourceScallopTrailingOption[A])parseErased(args sourceScallopCallList)(sourceScallopErasedParseResult,bool){
 if !d.sourceCliDescriptorKnown(){return nil,false}
 r,known:=d.converter.parseCached(args);if !known{return nil,false};return r,true
}
func(d *sourceScallopSimpleOption[A])defaultErased()(sourceoption.Option[any],bool){
 if !d.sourceCliDescriptorKnown(){return sourceoption.Option[any]{},false}
 opt,known:=d.defaultValue();if !known{return sourceoption.Option[any]{},false}
 return sourceoption.CovariantView[A,any](opt)
}
func(d *sourceScallopTrailingOption[A])defaultErased()(sourceoption.Option[any],bool){
 if !d.sourceCliDescriptorKnown(){return sourceoption.Option[any]{},false}
 opt,known:=d.defaultValue();if !known{return sourceoption.Option[any]{},false}
 return sourceoption.CovariantView[A,any](opt)
}
// Selected actual case-class equality identity/definite unequal name.
// Other non-identical same-name products are not guessed from function
// closures, converter caches or native projection.
func sourceScallopDescriptorEqual(a,b sourceScallopDescriptor)(bool,bool){
 if a==nil||b==nil||!a.sourceCliDescriptorKnown()||!b.sourceCliDescriptorKnown(){return false,false}
 if a==b{return true,true}
 if a.positional()!=b.positional(){return false,true}
 if a.nameValue()!=b.nameValue(){return false,true}
 return false,false
}

func(r *sourceScallopParseResult[A])leftMessage()(string,bool){
 if !r.known()||r.right{return "",false};return r.message,true
}

func(d *sourceScallopSimpleOption[A])validateErased(value any)(bool,bool){
 if !d.sourceCliDescriptorKnown(){return false,false}
 v,ok:=value.(A);if !ok{return false,false}
 return d.validator(v)
}
func(d *sourceScallopTrailingOption[A])validateErased(value any)(bool,bool){
 if !d.sourceCliDescriptorKnown(){return false,false}
 v,ok:=value.(A);if !ok{return false,false}
 return d.validator(v)
}

func(d *sourceScallopSimpleOption[A])explicitShort()sourceoption.Option[uint16]{return d.short}
func(d *sourceScallopTrailingOption[A])explicitShort()sourceoption.Option[uint16]{return sourceoption.None[uint16]()}
