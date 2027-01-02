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
// Scallop 4.0.4 Scallop.scala37–72,318–320: immutable selected
// root builder, actual default argument values and appendOption copy.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceScallopHelpFormatter struct{self *sourceScallopHelpFormatter}
func newSourceScallopHelpFormatter()*sourceScallopHelpFormatter{f:=&sourceScallopHelpFormatter{};f.self=f;return f}
// Nonempty groups/subbuilders not admitted by this selected root owner.
type sourceScallopOptionGroupBinding struct{header string;options sourcewriterlist.List[sourceScallopDescriptor]}
type sourceScallopSubBuilderBinding struct{name string;builder *sourceScallopBuilder}
type sourceScallopParsedBinding struct{option sourceScallopDescriptor;invocation *sourceScallopInvocation}
type sourceScallopBuilderParseResult struct{
 opts sourcewriterlist.List[*sourceScallopParsedBinding]
 subcommand sourceoption.Option[string]
 subcommandArgs sourcewriterlist.List[string]
}
type sourceScallopBuilderFields struct{
 args sourcewriterlist.List[string]
 opts,mainOptions sourcewriterlist.List[sourceScallopDescriptor]
 optionGroups sourcewriterlist.List[*sourceScallopOptionGroupBinding]
 vers,bann,foot sourceoption.Option[string]
 descr string
 helpWidth sourceoption.Option[int32]
 shortSubcommandsHelp,appendDefaultToDescription,noshort bool
 helpFormatter *sourceScallopHelpFormatter
 subbuilders sourcewriterlist.List[*sourceScallopSubBuilderBinding]
}
type sourceScallopBuilder struct{
 self *sourceScallopBuilder
 f sourceScallopBuilderFields
 parent sourceoption.Option[*sourceScallopBuilder]
 parsed rt.Lazy[*sourceScallopBuilderParseResult]
 getHelpOption rt.Lazy[sourceScallopDescriptor]
 getVersionOption rt.Lazy[sourceoption.Option[sourceScallopDescriptor]]
}
func sourceScallopBuilderFieldsKnown(f sourceScallopBuilderFields)bool{
 if !f.args.Known()||!f.opts.Known()||!f.mainOptions.Known()||f.mainOptions.Len()!=0||!f.optionGroups.Known()||f.optionGroups.Len()!=0||
 !f.vers.Known()||!f.bann.Known()||!f.foot.Known()||!f.helpWidth.Known()||f.helpFormatter==nil||f.helpFormatter.self!=f.helpFormatter||
 !f.subbuilders.Known()||f.subbuilders.Len()!=0{return false}
 known:=true
 f.opts.Each(func(o sourceScallopDescriptor){if o==nil||!o.sourceCliDescriptorKnown(){known=false}})
 return known
}
func sourceNewScallopBuilder(f sourceScallopBuilderFields)(*sourceScallopBuilder,bool){
 if !sourceScallopBuilderFieldsKnown(f){return nil,false}
 b:=&sourceScallopBuilder{f:f};b.self=b
 b.parent=sourceoption.None[*sourceScallopBuilder]()
 return b,true
}
func sourceScallopBuilderInitial(args sourcewriterlist.List[string])(*sourceScallopBuilder,bool){
 if !args.Known(){return nil,false}
 opts:=sourcewriterlist.Nil[sourceScallopDescriptor]()
 mainOptions:=sourcewriterlist.Nil[sourceScallopDescriptor]()
 optionGroups:=sourcewriterlist.Nil[*sourceScallopOptionGroupBinding]()
 vers:=sourceoption.None[string]()
 bann:=sourceoption.None[string]()
 foot:=sourceoption.None[string]()
 descr:=""
 helpWidth:=sourceoption.None[int32]()
 shortSubcommandsHelp:=false
 appendDefaultToDescription:=false
 noshort:=false
 helpFormatter:=newSourceScallopHelpFormatter()
 subbuilders:=sourcewriterlist.Nil[*sourceScallopSubBuilderBinding]()
 return sourceNewScallopBuilder(sourceScallopBuilderFields{
 args,opts,mainOptions,optionGroups,vers,bann,foot,descr,helpWidth,
 shortSubcommandsHelp,appendDefaultToDescription,noshort,helpFormatter,subbuilders})
}
func(b *sourceScallopBuilder)known()bool{
 return b!=nil&&b.self==b&&b.parent.Known()&&b.parent.IsEmpty()&&sourceScallopBuilderFieldsKnown(b.f)
}
func(b *sourceScallopBuilder)appendOption(option sourceScallopDescriptor)(*sourceScallopBuilder,bool){
 if !b.known()||option==nil||!option.sourceCliDescriptorKnown(){return nil,false}
 // copy default getters preserve the other primary values in their slots.
 f:=b.f
 f.opts=sourcewriterlist.AppendOne(b.f.opts,option)
 return sourceNewScallopBuilder(f)
}
