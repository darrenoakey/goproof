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
// Scallop 4.0.4 DefaultConverters.scala98–164 actual final eager
// trait List converters, property converters, tallyConverter.
package scallop
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
type sourceScallopDefaultTrait struct{
 prefix *sourceScallopBigDurationPrefix
 byteListConverter *sourceScallopConverter[sourcewriterlist.List[int8]]
 shortListConverter *sourceScallopConverter[sourcewriterlist.List[int16]]
 intListConverter *sourceScallopConverter[sourcewriterlist.List[int32]]
 longListConverter *sourceScallopConverter[sourcewriterlist.List[int64]]
 floatListConverter *sourceScallopConverter[sourcewriterlist.List[float32]]
 doubleListConverter *sourceScallopConverter[sourcewriterlist.List[float64]]
 stringListConverter *sourceScallopConverter[sourcewriterlist.List[string]]
 bytePropsConverter *sourceScallopConverter[scalachamp.Map[string,int8]]
 shortPropsConverter *sourceScallopConverter[scalachamp.Map[string,int16]]
 intPropsConverter *sourceScallopConverter[scalachamp.Map[string,int32]]
 longPropsConverter *sourceScallopConverter[scalachamp.Map[string,int64]]
 floatPropsConverter *sourceScallopConverter[scalachamp.Map[string,float32]]
 doublePropsConverter *sourceScallopConverter[scalachamp.Map[string,float64]]
 charPropsConverter *sourceScallopConverter[scalachamp.Map[string,uint16]]
 stringPropsConverter *sourceScallopConverter[scalachamp.Map[string,string]]
 tallyConverter *sourceScallopConverter[int32]
}
func sourceScallopTallyParse(s sourceScallopCallList)(*sourceScallopParseResult[int32],bool){
 if !s.Known(){return nil,false}
 for xs:=s;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){
  first:=sourcewriterlist.Head(xs);if !first.known(){return nil,false}
  if !first.args.IsEmpty(){return sourceScallopLeft[int32]("this option doesn't need arguments"),true}
 }
 if !s.IsEmpty(){return sourceScallopRight(sourceoption.Some(int32(s.Len()))),true}
 return sourceScallopRight(sourceoption.None[int32]()),true
}
func newSourceScallopDefaultTrait(prefix *sourceScallopBigDurationPrefix)(*sourceScallopDefaultTrait,bool){
 if prefix==nil||prefix.prefix==nil||prefix.prefix.prefix==nil||prefix.prefix.prefix.prefix==nil||
 !prefix.bigIntConverter.known()||!prefix.bigDecimalConverter.known()||!prefix.durationConverter.known()||!prefix.finiteDurationConverter.known(){return nil,false}
 d:=&sourceScallopDefaultTrait{prefix:prefix}
 var known bool
 d.byteListConverter,known=sourceScallopListArgConverter(sourceScallopByteConversion);if !known{return nil,false}
 d.shortListConverter,known=sourceScallopListArgConverter(sourceScallopShortConversion);if !known{return nil,false}
 d.intListConverter,known=sourceScallopListArgConverter(sourceScallopIntConversion);if !known{return nil,false}
 d.longListConverter,known=sourceScallopListArgConverter(sourceScallopLongConversion);if !known{return nil,false}
 d.floatListConverter,known=sourceScallopListArgConverter(sourceScallopFloatConversion);if !known{return nil,false}
 d.doubleListConverter,known=sourceScallopListArgConverter(sourceScallopDoubleConversion);if !known{return nil,false}
 d.stringListConverter,known=sourceScallopListArgConverter(sourceScallopIdentityString);if !known{return nil,false}
 floats:=prefix.prefix;integral:=floats.prefix;head:=integral.prefix
 d.bytePropsConverter,known=sourceScallopPropsConverter(integral.byteConverter);if !known{return nil,false}
 d.shortPropsConverter,known=sourceScallopPropsConverter(integral.shortConverter);if !known{return nil,false}
 d.intPropsConverter,known=sourceScallopPropsConverter(integral.intConverter);if !known{return nil,false}
 d.longPropsConverter,known=sourceScallopPropsConverter(integral.longConverter);if !known{return nil,false}
 d.floatPropsConverter,known=sourceScallopPropsConverter(floats.floatConverter);if !known{return nil,false}
 d.doublePropsConverter,known=sourceScallopPropsConverter(floats.doubleConverter);if !known{return nil,false}
 d.charPropsConverter,known=sourceScallopPropsConverter(head.charConverter);if !known{return nil,false}
 d.stringPropsConverter,known=sourceScallopPropsConverter(head.stringConverter);if !known{return nil,false}
 d.tallyConverter,known=newSourceScallopConverter(sourceScallopFlagArgType,sourceScallopTallyParse);if !known{return nil,false}
 return d,true
}
