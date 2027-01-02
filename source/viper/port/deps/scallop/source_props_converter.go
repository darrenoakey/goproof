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
// Scallop 4.0.4 DefaultConverters.scala118–143 actual selected
// propsConverter source map/flatten/trim/filter/split/map/toMap.
// Original JDK Pattern/String fixed regex split/trim/replace selection;
// Java Matcher/Array physical backing and errors held.
package scallop
import("strings";"unicode/utf8";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceScallopPropsArray struct{values []string}
// Only original (?<!\), or (?<!\)=, limit 0: actual positive
//-width separators not immediately preceded by backslash, trailing
// empty fields removed, no-match array retains original String.
func sourceScallopPropsSplit(s string,sep byte)(*sourceScallopPropsArray,bool){
 if !utf8.ValidString(s)||(sep!=','&&sep!='='){return nil,false}
 for i:=0;i<len(s);i++{if s[i]>127{return nil,false}}
 out:=&sourceScallopPropsArray{}
 index:=0
 for i:=0;i<len(s);i++{
  if s[i]!=sep||i>0&&s[i-1]=='\'{continue}
  out.values=append(out.values,s[index:i]);index=i+1
 }
 if index==0{out.values=append(out.values,s);return out,true}
 out.values=append(out.values,s[index:])
 n:=len(out.values);for n>0&&out.values[n-1]==""{n--}
 out.values=out.values[:n]
 return out,true
}
func sourceScallopPropsTrim(s string)(string,bool){
 if !utf8.ValidString(s){return "",false}
 for i:=0;i<len(s);i++{if s[i]>127{return "",false}}
 start,end:=0,len(s)
 for start<end&&s[start]<=0x20{start++}
 for end>start&&s[end-1]<=0x20{end--}
 return s[start:end],true
}
func sourceScallopPropsCommaFlatMap(s sourcewriterlist.List[string])(sourcewriterlist.List[string],bool){
 if !s.Known(){return sourcewriterlist.List[string]{},false}
 current:=s;var array *sourceScallopPropsArray;index:=0
 return sourcewriterlist.FromIteratorQualified(func()(string,bool,bool){
  for {
   if array!=nil&&index<len(array.values){a:=array.values[index];index++;return a,true,true}
   if current.IsEmpty(){return "",false,true}
   value:=sourcewriterlist.Head(current);current=sourcewriterlist.DropOne(current)
   var known bool
   array,known=sourceScallopPropsSplit(value,',');if !known{return "",false,false};index=0
  }
 })
}
type sourceScallopPropsPair[A any]struct{key string;value A}
func sourceScallopPropsConverter[A any](conv *sourceScallopConverter[A])(*sourceScallopConverter[scalachamp.Map[string,A]],bool){
 if !conv.known(){return nil,false}
 return newSourceScallopConverter(sourceScallopManyArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[scalachamp.Map[string,A]],bool){
  if !s.Known(){return nil,false}
  args,known:=sourcewriterlist.MapQualified(s,func(c *sourceScallopInvocation)(sourcewriterlist.List[string],bool){if !c.known(){return sourcewriterlist.List[string]{},false};return c.args,true})
  if !known{return nil,false}
  flattened,known:=sourcewriterlist.FlatMapSeq(args,func(v sourcewriterlist.List[string])(sourcewriterlist.List[string],sourcewritervec.SourceWriterEffectVector[string],bool){return v,sourcewritervec.SourceWriterEffectVector[string]{},v.Known()})
  if !known{return nil,false}
  trimmed,known:=sourcewriterlist.MapQualified(flattened,sourceScallopPropsTrim);if !known{return nil,false}
  filtered,known:=sourcewriterlist.FilterQualified(trimmed,func(s string)(bool,bool){return s!=",",true});if !known{return nil,false}
  split,known:=sourceScallopPropsCommaFlatMap(filtered);if !known{return nil,false}
  pairs:=sourcewriterlist.Map(split,func(s string)string{return strings.ReplaceAll(s,"\\,",",")})
  mapped,known:=sourcewriterlist.MapQualified(pairs,func(pair string)(*sourceScallopPropsPair[A],bool){
   raw,known:=sourceScallopPropsSplit(pair,'=');if !known{return nil,false}
   // Original Array.map complete before independent kv(0),kv(1).
   kv:=make([]string,len(raw.values))
   for i,v:=range raw.values{kv[i]=strings.ReplaceAll(v,"\\=","=")}
   if len(kv)<2{return nil,false}
   key,value:=kv[0],kv[1]
   invocation,known:=newSourceScallopInvocation("",sourcewriterlist.Literal(value));if !known{return nil,false}
   result,known:=conv.parse(sourcewriterlist.Literal(invocation));if !known||!result.known()||!result.right||result.value.IsEmpty(){return nil,false}
   return &sourceScallopPropsPair[A]{key,result.value.Get()},true
  })
  if !known{return nil,false}
  // Original strict whole map before toMap. Actual MapBuilder path
  // replaces bindings; general value reference law is unqualified.
  ops,known:=sourceScallopStringOps();if !known{return nil,false}
  mapOps,known:=scalachamp.NewMapOps(ops,func(A,A)(bool,bool){return false,false});if !known{return nil,false}
  builder,known:=scalachamp.NewMapBuilder(mapOps,scalachamp.SmallMapFactory);if !known{return nil,false}
  for xs:=mapped;!xs.IsEmpty();xs=sourcewriterlist.DropOne(xs){p:=sourcewriterlist.Head(xs);if !builder.Add(p.key,p.value){return nil,false}}
  m:=builder.Result()
  if m.Len()==0{return sourceScallopRight(sourceoption.None[scalachamp.Map[string,A]]()),true}
  return sourceScallopRight(sourceoption.Some(m)),true
 })
}
