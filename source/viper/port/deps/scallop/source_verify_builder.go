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
// Scallop 4.0.4 Scallop.scala488–558 selected actual verify root.
// Help/version exception effects and subcommand nonempty held.
package scallop
import("unicode/utf16";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceScallopStringOptionEqual(a,b sourceoption.Option[string])(bool,bool){
 if !a.Known()||!b.Known(){return false,false}
 if sourceoption.Same(a,b){return true,true}
 if a.IsDefined()!=b.IsDefined(){return false,true}
 if a.IsEmpty(){return true,true}
 return sourceScallopStringEqual(a.Get(),b.Get())
}
func sourceScallopHelpInvocation(args sourcewriterlist.List[string],option sourceScallopDescriptor)(bool,bool){
 if !args.Known()||option==nil||!option.sourceCliDescriptorKnown(){return false,false}
 short:=option.explicitShort();if !short.Known(){return false,false}
 actualHead:=sourcewriterlist.HeadOption(args)
 expected:=sourceoption.Some("--"+option.nameValue())
 matched,known:=sourceScallopStringOptionEqual(actualHead,expected);if !known||matched{return matched,known}
 shortMatched:=sourceoption.None[bool]()
 if short.IsDefined(){
  ch:=short.Get()
  // Selected valid UTF16 single Char excluding unpaired surrogate.
  if ch>=0xd800&&ch<=0xdfff{return false,false}
  actualHead=sourcewriterlist.HeadOption(args)
  expected=sourceoption.Some("-"+string(utf16.Decode([]uint16{ch})))
  equal,known:=sourceScallopStringOptionEqual(actualHead,expected);if !known{return false,false}
  shortMatched=sourceoption.Some(equal)
 }
 if shortMatched.IsDefined(){return shortMatched.Get(),true}
 return false,true
}
func(b *sourceScallopBuilder)verifySelected(flagGetter func()(*sourceScallopConverter[bool],bool))(*sourceScallopBuilder,bool){
 if !b.known()||flagGetter==nil{return nil,false}
 if !b.verifyNamesSelected(){return nil,false}
 help,known:=b.helpOptionSelected(flagGetter);if !known{return nil,false}
 requested,known:=sourceScallopHelpInvocation(b.f.args,help);if !known||requested{return nil,false} // Help exception held
 version,known:=b.versionOptionSelected(flagGetter);if !known{return nil,false}
 if version.IsDefined(){
  requested,known=sourceScallopHelpInvocation(b.f.args,version.Get());if !known||requested{return nil,false} // Version held
 }
 if _,known=b.parsedValue(sourceScallopParseTailSelected);!known{return nil,false}
 parsed,known:=b.parsedValue(sourceScallopParseTailSelected);if !known||!parsed.subcommand.Known(){return nil,false}
 // Actual parsed.subcommand.map on canonical None; nonempty held.
 if parsed.subcommand.IsDefined(){return nil,false}
 if !b.verifyOptionsSelected(){return nil,false}
 return b,true
}
