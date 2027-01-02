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
// Scallop 4.0.4 ScallopConfBase.scala146–203,428–470
// selected explicit name, absent group and root opt/trailArg callbacks.
package scallop
import("unicode/utf8";"unicode/utf16";"gobra-direct/viper/deps/sourceoption")
func sourceScallopConfigOption[A any](c *sourceScallopConfig,resolvedName string,descriptor sourceScallopDescriptor)(*sourceScallopOption[A],bool){
 if !c.known()||descriptor==nil||!descriptor.sourceCliDescriptorKnown(){return nil,false}
 if !c.appendOption(descriptor){return nil,false}
 return newSourceScallopOption(func()(string,bool){return resolvedName,true},sourceoption.Some[sourceCliDescriptor](descriptor),0,
 func()sourceScallopValueFn[A]{
  return func(name string)(sourceoption.Option[A],bool){
   if !c.known()||!c.verified{return sourceoption.Option[A]{},false}
   // Actual rootConfig is this; getPrefix loop has zero iterations.
   builder:=c.builder
   prefix:=""
   value,known:=builder.getSelected(prefix+name);if !known{return sourceoption.Option[A]{},false}
   return sourceoption.NarrowView[any,A](value)
  }
 },
 func()sourceScallopSuppliedFn{
  return func(name string)(bool,bool){
   if !c.known()||!c.verified{return false,false}
   builder:=c.builder
   prefix:=""
   return builder.isSuppliedSelected(prefix+name)
  }
 })
}
func sourceScallopDefaultA[A any](conv *sourceScallopConverter[A],actualFlag *sourceScallopConverter[bool],defaultValue func()(sourceoption.Option[A],bool))(func()(sourceoption.Option[A],bool),bool){
 if !conv.known()||!actualFlag.known()||actualFlag.argType!=sourceScallopFlagArgType()||defaultValue==nil{return nil,false}
 if any(conv)==any(actualFlag){
  flagDefault:=sourceScallopFlagDefault(func()(sourceoption.Option[bool],bool){
   value,known:=defaultValue();if !known{return sourceoption.Option[bool]{},false}
   untyped,known:=sourceoption.CovariantView[A,any](value);if !known{return sourceoption.Option[bool]{},false}
   return sourceoption.NarrowView[any,bool](untyped)
  })
  return func()(sourceoption.Option[A],bool){
   value,known:=flagDefault();if !known{return sourceoption.Option[A]{},false}
   untyped,known:=sourceoption.CovariantView[bool,any](value);if !known{return sourceoption.Option[A]{},false}
   return sourceoption.NarrowView[any,A](untyped)
  },true
 }
 return func()(sourceoption.Option[A],bool){return defaultValue()},true
}
func sourceScallopExplicitOpt[A any](c *sourceScallopConfig,name string,short uint16,descr string,defaultValue func()(sourceoption.Option[A],bool),validate func(A)(bool,bool),required bool,argName string,hidden,noshort bool,conv *sourceScallopConverter[A],flagGetter func()(*sourceScallopConverter[bool],bool))(*sourceScallopOption[A],bool){
 if !c.known()||!utf8.ValidString(name)||validate==nil{return nil,false}
 resolvedName:=name // explicit non-null source String, generated names held
 units:=utf16.Encode([]rune(resolvedName));if len(units)==0{return nil,false}
 first:=units[0]
 // Exact ASCII digit and surrogate law; non-ASCII BMP Unicode table held.
 if first>127&&(first<0xd800||first>0xdfff){return nil,false}
 if first>='0'&&first<='9'{return nil,false}
 if flagGetter==nil{return nil,false}
 actualFlag,known:=flagGetter();if !known{return nil,false}
 actualDefault,known:=sourceScallopDefaultA(conv,actualFlag,defaultValue);if !known{return nil,false}
 shortOpt:=sourceoption.None[uint16]()
 if short!=0&&!noshort{shortOpt=sourceoption.Some(short)}
 d,known:=newSourceScallopSimpleOption(resolvedName,shortOpt,descr,required,conv,actualDefault,func(a A)(bool,bool){return validate(a)},argName,hidden,noshort);if !known{return nil,false}
 return sourceScallopConfigOption[A](c,resolvedName,d)
}
func sourceScallopExplicitTrailArg[A any](c *sourceScallopConfig,name,descr string,validate func(A)(bool,bool),required bool,defaultValue func()(sourceoption.Option[A],bool),hidden bool,conv *sourceScallopConverter[A],flagGetter func()(*sourceScallopConverter[bool],bool))(*sourceScallopOption[A],bool){
 if !c.known()||!utf8.ValidString(name)||validate==nil{return nil,false}
 resolvedName:=name
 if flagGetter==nil{return nil,false}
 actualFlag,known:=flagGetter();if !known{return nil,false}
 actualDefault,known:=sourceScallopDefaultA(conv,actualFlag,defaultValue);if !known{return nil,false}
 d,known:=newSourceScallopTrailingOption(resolvedName,required,descr,conv,func(a A)(bool,bool){return validate(a)},actualDefault,hidden);if !known{return nil,false}
 return sourceScallopConfigOption[A](c,resolvedName,d)
}
