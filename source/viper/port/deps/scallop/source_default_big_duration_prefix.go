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
// Scallop 4.0.4 DefaultConverters.scala69–79 actual BigInt,
// BigDecimal, Duration, FiniteDuration eager converter construction.
// Duration's original module demand is by callback, not here.
package scallop
type sourceScallopBigDurationPrefix struct{
 prefix *sourceScallopFloatPrefix
 bigIntConverter *sourceScallopConverter[*sourceScallopBigInt]
 bigDecimalConverter *sourceScallopConverter[*sourceScallopBigDecimal]
 durationConverter *sourceScallopConverter[sourceScallopDuration]
 finiteDurationConverter *sourceScallopConverter[*sourceScallopFiniteDuration]
}
func newSourceScallopBigDurationPrefix(prefix *sourceScallopFloatPrefix,durationModule func()(*sourceScallopDurationModule,bool))(*sourceScallopBigDurationPrefix,bool){
 if prefix==nil||!prefix.floatConverter.known()||!prefix.doubleConverter.known()||durationModule==nil{return nil,false}
 p:=&sourceScallopBigDurationPrefix{prefix:prefix}
 bi,known:=sourceScallopSingleArgConverter(sourceScallopBigIntConversion,sourceScallopNumberHandler[*sourceScallopBigInt]("integer"));if !known{return nil,false};p.bigIntConverter=bi
 bd,known:=sourceScallopSingleArgConverter(sourceScallopBigDecimalConversion,sourceScallopNumberHandler[*sourceScallopBigDecimal]("decimal"));if !known{return nil,false};p.bigDecimalConverter=bd
 duration,known:=sourceScallopSingleArgConverter(func(s string)(sourceScallopDuration,bool){
  module,known:=durationModule();if !known||module==nil{return nil,false}
  return module.applyString(s)
 },sourceScallopEmptyHandler[sourceScallopDuration]());if !known{return nil,false};p.durationConverter=duration
 finite,known:=sourceScallopSingleArgConverter(func(s string)(*sourceScallopFiniteDuration,bool){
  module,known:=durationModule();if !known||module==nil{return nil,false}
  d,known:=module.applyString(s);if !known{return nil,false}
  f,ok:=d.(*sourceScallopFiniteDuration)
  if !ok{return nil,false} // original IllegalArgumentException/formatter held
  return f,f.durationKnown()
 },sourceScallopEmptyHandler[*sourceScallopFiniteDuration]());if !known{return nil,false};p.finiteDurationConverter=finite
 return p,true
}
