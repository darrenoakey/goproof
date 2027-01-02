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
// Scallop 4.0.4 ScallopConfBase and ScallopConfValidations original
// selected root constructor state and immutable builder update.
package scallop
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceScallopValidationResult struct{right bool;message string}
type sourceScallopValidation func()*sourceScallopValidationResult
type sourceScallopOptionGroup struct{header string}
// Scala 2.13.18 mutable.ArrayBuffer actual empty default constructor:
// new 16-element array then mutationCount=0, array binding, size0=0.
// Nonempty mutation/checked iterators and physical backing held here.
type sourceScallopOptionGroupBuffer struct{
 self *sourceScallopOptionGroupBuffer
 data []*sourceScallopOptionGroup
 mutationCount int32
 size0 int
}
func newSourceScallopOptionGroupBuffer()*sourceScallopOptionGroupBuffer{
 initial:=make([]*sourceScallopOptionGroup,16)
 b:=&sourceScallopOptionGroupBuffer{}
 b.self=b;b.mutationCount=0;b.data=initial;b.size0=0;return b
}
type sourceScallopConfig struct{
 self *sourceScallopConfig
 args,commandNameAndAliases sourcewriterlist.List[string]
 validations sourcewriterlist.List[sourceScallopValidation]
 parentConfig *sourceScallopConfig
 isRootConfig bool
 subconfigs sourcewriterlist.List[*sourceScallopConfig]
 builder *sourceScallopBuilder
 guessOptionName bool
 gen int32
 verified bool
 mainOptions func()sourcewriterlist.List[sourceScallopDescriptor]
 optionGroups *sourceScallopOptionGroupBuffer
 printedName string
 errorMessageHandler func(string)
}
func newSourceScallopConfig(args,aliases sourcewriterlist.List[string])(*sourceScallopConfig,bool){
 if !args.Known()||!aliases.Known()||!aliases.IsEmpty(){return nil,false}
 c:=&sourceScallopConfig{args:args,commandNameAndAliases:aliases};c.self=c
 // Trait eager state precedes class body.
 c.validations=sourcewriterlist.Nil[sourceScallopValidation]()
 c.parentConfig=c
 c.isRootConfig=true
 c.subconfigs=sourcewriterlist.Nil[*sourceScallopConfig]()
 b,known:=sourceScallopBuilderInitial(args);if !known{return nil,false}
 c.builder=b
 c.guessOptionName=true
 c.gen=0
 c.verified=false
 c.mainOptions=func()sourcewriterlist.List[sourceScallopDescriptor]{return sourcewriterlist.Nil[sourceScallopDescriptor]()}
 c.optionGroups=newSourceScallopOptionGroupBuffer()
 c.printedName="scallop"
 c.errorMessageHandler=func(string){}
 return c,true
}
func(c *sourceScallopConfig)known()bool{
 if c==nil||c.self!=c||c.parentConfig!=c||!c.isRootConfig||!c.args.Known()||!c.commandNameAndAliases.Known()||!c.commandNameAndAliases.IsEmpty()||
 !c.subconfigs.Known()||!c.subconfigs.IsEmpty()||!c.validations.Known()||!c.builder.known()||c.mainOptions==nil||c.errorMessageHandler==nil{return false}
 b:=c.optionGroups
 if b==nil||b.self!=b||b.mutationCount!=0||b.size0!=0||len(b.data)!=16{return false}
 same,known:=sourcewriterlist.Same(c.args,c.builder.f.args)
 return known&&same
}
func(c *sourceScallopConfig)editBuilder(f func(*sourceScallopBuilder)(*sourceScallopBuilder,bool))bool{
 if !c.known()||f==nil{return false}
 next,known:=f(c.builder);if !known||!next.known(){return false}
 same,known:=sourcewriterlist.Same(c.args,next.f.args);if !known||!same{return false}
 c.builder=next;return true
}
func(c *sourceScallopConfig)appendOption(d sourceScallopDescriptor)bool{
 return c.editBuilder(func(b *sourceScallopBuilder)(*sourceScallopBuilder,bool){return b.appendOption(d)})
}
