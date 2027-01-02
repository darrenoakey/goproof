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
// Scallop 4.0.4 Scallop.scala538–555 original verify opts.foreach
// selected successful parse/required/default/validator callback region.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func(b *sourceScallopBuilder)verifyOptionSelected(o sourceScallopDescriptor)bool{
 if !b.known()||o==nil||!o.sourceCliDescriptorKnown(){return false}
 args,known:=b.optionCalls(o);if !known{return false}
 result,known:=o.parseErased(args);if !known||!result.isRight(){return false} // WrongOptionFormat held
 if o.requiredValue(){
  // Original Either.fold Right isDefined; default only when false.
  value,known:=result.erasedValue();if !known{return false}
  if !value.IsDefined(){
   defaultValue,known:=o.defaultErased();if !known||!defaultValue.IsDefined(){return false} // RequiredOptionNotFound held
  }
 }
 value,known:=b.getSelected(o.nameValue());if !known{return false}
 validated:=sourceoption.None[bool]()
 if value.IsDefined(){
  v,known:=o.validateErased(value.Get());if !known{return false}
  validated=sourceoption.Some(v)
 }
 if validated.IsDefined()&&!validated.Get(){return false} // ValidationFailure held
 return true
}
func(b *sourceScallopBuilder)verifyOptionsSelected()bool{
 if !b.known(){return false}
 for xs:=b.f.opts;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
  if !b.verifyOptionSelected(sourcewriterlist.Head(xs)){return false}
 }
 return true
}
