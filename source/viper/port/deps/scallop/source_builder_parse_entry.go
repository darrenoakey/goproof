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
// Scallop 4.0.4 actual selected loadArgList and no-subcommand parse entry.
package scallop
import("strings";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceScallopLoadArgumentList(args sourcewriterlist.List[string])(sourcewriterlist.List[string],bool){
 if !args.Known(){return sourcewriterlist.List[string]{},false}
 head:=sourcewriterlist.HeadOption(args)
 if head.IsDefined()&&strings.HasPrefix(head.Get(),"@"){
 // Original file or stdin reader and tokenizer not yet qualified.
 return sourcewriterlist.List[string]{},false
 }
 return args,true
}
type sourceScallopParseTail func(*sourceScallopBuilder,sourcewriterlist.List[*sourceScallopParsedBinding],sourcewriterlist.List[string],sourcewriterlist.List[string])(sourcewriterlist.List[*sourceScallopParsedBinding],bool)
func(b *sourceScallopBuilder)parseEntry(args sourcewriterlist.List[string],parse sourceScallopParseTail)(*sourceScallopBuilderParseResult,bool){
 if !b.known()||!args.Known()||parse==nil{return nil,false}
 // Selected root subbuilders is the actual Nil. Complete filter/sortBy
 // before headOption; neither callback can be invoked on this receiver.
 filtered,known:=sourcewriterlist.FilterQualified(b.f.subbuilders,func(*sourceScallopSubBuilderBinding)(bool,bool){return false,false});if !known{return nil,false}
 if filtered.Len()!=0{return nil,false}
 sorted,known:=sourcewriterlist.Sorted(filtered,func(*sourceScallopSubBuilderBinding,*sourceScallopSubBuilderBinding)int{panic("unqualified Scallop subbuilder ordering")});if !known{return nil,false}
 found:=sourcewriterlist.HeadOption(sorted)
 if found.IsDefined(){return nil,false}
 acc:=sourcewriterlist.Nil[*sourceScallopParsedBinding]()
 // args.toList on actual List retains args, not a separate projection.
 leading:=sourcewriterlist.Nil[string]()
 opts,known:=parse(b,acc,args,leading);if !known||!opts.Known(){return nil,false}
 return &sourceScallopBuilderParseResult{opts:opts,subcommand:sourceoption.None[string](),subcommandArgs:sourcewriterlist.Nil[string]()},true
}
func(b *sourceScallopBuilder)parsedValue(parse sourceScallopParseTail)(*sourceScallopBuilderParseResult,bool){
 if !b.known()||parse==nil{return nil,false}
 return b.parsed.GetQualified(func()(*sourceScallopBuilderParseResult,bool){
  args,known:=sourceScallopLoadArgumentList(b.f.args);if !known{return nil,false}
  return b.parseEntry(args,parse)
 },func(r *sourceScallopBuilderParseResult)bool{return r!=nil&&r.opts.Known()&&r.subcommand.Known()&&r.subcommand.IsEmpty()&&r.subcommandArgs.Known()&&r.subcommandArgs.Len()==0})
}
