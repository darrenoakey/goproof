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
// Scallop 4.0.4 ScallopConf.scala final eager errorMessageHandler
// assignment, actual root concrete constructor after base fields.
// DynamicVariable/Console/Compat.exit physical execution held.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceScallopConcreteEffects struct{
 colorOverride func()(sourceoption.Option[bool],bool)
 consoleDefined func()(bool,bool)
 printErrorLine func(string)bool
 exit func(int32)bool
}
func sourceScallopConcreteEffectsKnown(e sourceScallopConcreteEffects)bool{
 return e.colorOverride!=nil&&e.consoleDefined!=nil&&e.printErrorLine!=nil&&e.exit!=nil
}
func newSourceScallopConcreteConfig(args,aliases sourcewriterlist.List[string],effects sourceScallopConcreteEffects)(*sourceScallopConfig,bool){
 if !sourceScallopConcreteEffectsKnown(effects){return nil,false}
 c,known:=newSourceScallopConfig(args,aliases);if !known{return nil,false}
 // Original final class body replaces base no-op; captures c and effects.
 c.errorMessageHandler=func(message string){
  override,known:=effects.colorOverride();if !known||!override.Known(){panic("unqualified Scallop DynamicVariable")}
  var colored bool
  if override.IsDefined(){colored=override.Get()}else{
   colored,known=effects.consoleDefined();if !known{panic("unqualified Scallop System.console")}
  }
  var line string
  if colored{line="[[31m"+c.printedName+"[0m] Error: "+message}else{line="["+c.printedName+"] Error: "+message}
  // Exact selected %s String arguments; original console print precedes exit(1).
  if !effects.printErrorLine(line){panic("unqualified Scallop error line")}
  if !effects.exit(1){panic("unqualified Scallop Compat.exit")}
 }
 return c,true
}
