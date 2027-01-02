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
// Scallop 4.0.4 ScallopConfBase.scala626–648,1059–1089
// and generated ScallopConfValidations.scala353–356 selected root.
package scallop
import("strings";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceScallopValidateOpt2[A,B any](c *sourceScallopConfig,first *sourceScallopOption[A],second *sourceScallopOption[B],fn func(sourceoption.Option[A],sourceoption.Option[B])(*sourceScallopValidationResult,bool))bool{
 if !c.known()||!first.known()||!second.known()||fn==nil{return false}
 callback:=sourceScallopValidation(func()*sourceScallopValidationResult{
  a,known:=first.ToOption();if !known{return nil}
  b,known:=second.ToOption();if !known{return nil}
  value,known:=fn(a,b);if !known{return nil};return value
 })
 c.validations=sourcewriterlist.AppendOne(c.validations,callback)
 return true
}
func(c *sourceScallopConfig)verifyConfSelected(guess func(*sourceScallopConfig)bool)bool{
 if !c.known(){return false}
 if !c.editBuilder(func(b *sourceScallopBuilder)(*sourceScallopBuilder,bool){
  // Actual _mainOptions().toList on selected List, then empty ArrayBuffer.toList.map.
  mainOptions:=c.mainOptions();if !mainOptions.Known()||!mainOptions.IsEmpty(){return nil,false}
  if c.optionGroups.size0!=0{return nil,false}
  groups:=sourcewriterlist.Nil[*sourceScallopOptionGroup]()
  converted,known:=sourcewriterlist.MapQualified(groups,func(*sourceScallopOptionGroup)(*sourceScallopOptionGroupBinding,bool){return nil,false})
  if !known{return nil,false}
  f:=b.f;f.mainOptions=mainOptions;f.optionGroups=converted
  return sourceNewScallopBuilder(f)
 }){return false}
 if c.guessOptionName{
  if guess==nil||!guess(c){return false} // actual reflection callback held
 }
 for xs:=c.builder.f.opts;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
  o:=sourcewriterlist.Head(xs)
  if o==nil||!o.sourceCliDescriptorKnown(){return false}
  if strings.HasPrefix(o.nameValue(),"	"){return false} // original name guessing errors held
 }
 return true
}
func(c *sourceScallopConfig)runValidationsSelected()bool{
 if !c.known(){return false}
 for xs:=c.validations;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
  f:=sourcewriterlist.Head(xs);if f==nil{return false}
  result:=f();if result==nil||!result.right{return false} // ValidationFailure held
 }
 parsed,known:=c.builder.parsedValue(sourceScallopParseTailSelected);if !known||!parsed.subcommand.Known(){return false}
 // Original getSubbuilder flatMap then outer for on canonical None.
 if parsed.subcommand.IsDefined(){return false}
 return true
}
func(c *sourceScallopConfig)verifyBuilderSelected(flagGetter func()(*sourceScallopConverter[bool],bool))bool{
 if !c.known()||flagGetter==nil{return false}
 c.verified=true
 if _,known:=c.builder.verifySelected(flagGetter);!known{return false} // original caught Exception/onError held
 return c.runValidationsSelected()
}
func(c *sourceScallopConfig)verifySelected(flagGetter func()(*sourceScallopConverter[bool],bool),guess func(*sourceScallopConfig)bool)bool{
 if !c.verifyConfSelected(guess){return false}
 return c.verifyBuilderSelected(flagGetter)
}
