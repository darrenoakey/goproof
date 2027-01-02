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
// Scallop 4.0.4 ValueConverter.scala and DefaultConverters.scala
// actual selected flag/string parse and mutable parseCached.
package scallop
import("unicode/utf8";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
// Actual immutable Tuple2(String,List[String]) source binding.
type sourceScallopInvocation struct{self *sourceScallopInvocation;name string;args sourcewriterlist.List[string]}
func newSourceScallopInvocation(name string,args sourcewriterlist.List[string])(*sourceScallopInvocation,bool){
 if !utf8.ValidString(name)||!args.Known(){return nil,false}
 v:=&sourceScallopInvocation{name:name,args:args};v.self=v;return v,true
}
func(v *sourceScallopInvocation)known()bool{return v!=nil&&v.self==v&&utf8.ValidString(v.name)&&v.args.Known()}
func sourceScallopStringEqual(a,b string)(bool,bool){if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return a==b,true}
func sourceScallopInvocationHash(v *sourceScallopInvocation)(uint32,bool){
 if !v.known(){return 0,false}
 name,k:=scalavalue.ScalaUTF16StringHash(v.name);if !k{return 0,false}
 args,k:=sourcewriterlist.Hash(v.args,scalavalue.ScalaUTF16StringHash);if !k{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("Tuple2",name,args)
}
func sourceScallopInvocationEqual(a,b *sourceScallopInvocation)(bool,bool){
 if !a.known()||!b.known(){return false,false}
 if a==b{return true,true}
 same,k:=sourceScallopStringEqual(a.name,b.name);if !k||!same{return same,k}
 return sourcewriterlist.Equal(a.args,b.args,sourceScallopStringEqual)
}
type sourceScallopCallList=sourcewriterlist.List[*sourceScallopInvocation]
func sourceScallopCallListOps()(*scalachamp.Ops[sourceScallopCallList],bool){
 return scalachamp.NewOps(func(v sourceScallopCallList)(uint32,bool){return sourcewriterlist.Hash(v,sourceScallopInvocationHash)},func(a,b sourceScallopCallList)(bool,bool){return sourcewriterlist.Equal(a,b,sourceScallopInvocationEqual)},sourcewriterlist.Same[*sourceScallopInvocation,*sourceScallopInvocation])
}
type sourceScallopParseResult[A any]struct{right bool;message string;value sourceoption.Option[A]}
func sourceScallopRight[A any](v sourceoption.Option[A])*sourceScallopParseResult[A]{return &sourceScallopParseResult[A]{right:true,value:v}}
func sourceScallopLeft[A any](s string)*sourceScallopParseResult[A]{return &sourceScallopParseResult[A]{message:s}}
func(r *sourceScallopParseResult[A])known()bool{return r!=nil&&(r.right&&r.value.Known()||!r.right&&!r.value.Known()&&utf8.ValidString(r.message))}
// Original ArgType case-object identities and actual constructor fn.
type sourceScallopArgType struct{self *sourceScallopArgType;kind uint8;format func(string)string}
func sourceNewScallopArgType(kind uint8,format func(string)string)*sourceScallopArgType{
 a:=&sourceScallopArgType{kind:kind,format:format};a.self=a;return a
}
var sourceScallopFlagCell,sourceScallopSingleCell,sourceScallopManyCell rt.Lazy[*sourceScallopArgType]
func sourceScallopFlagArgType()*sourceScallopArgType{return sourceScallopFlagCell.Get(func()*sourceScallopArgType{return sourceNewScallopArgType(1,func(string)string{return ""})})}
func sourceScallopSingleArgType()*sourceScallopArgType{return sourceScallopSingleCell.Get(func()*sourceScallopArgType{return sourceNewScallopArgType(2,func(n string)string{return "<"+n+">"})})}
func sourceScallopManyArgType()*sourceScallopArgType{return sourceScallopManyCell.Get(func()*sourceScallopArgType{return sourceNewScallopArgType(3,func(n string)string{return "<"+n+">..."})})}
func(a *sourceScallopArgType)known()bool{return a!=nil&&a.self==a&&a.kind>=1&&a.kind<=3&&a.format!=nil}
type sourceScallopConverter[A any]struct{
 self *sourceScallopConverter[A]
 parse func(sourceScallopCallList)(*sourceScallopParseResult[A],bool)
 cache *scalachamp.SourceMutableLookupMap[sourceScallopCallList,*sourceScallopParseResult[A]]
 argType *sourceScallopArgType
}
func newSourceScallopConverter[A any](argType func()*sourceScallopArgType,parse func(sourceScallopCallList)(*sourceScallopParseResult[A],bool))(*sourceScallopConverter[A],bool){
 if parse==nil||argType==nil{return nil,false}
 ops,k:=sourceScallopCallListOps();if !k{return nil,false}
 // Actual ValueConverter trait initializes private mutable HashMap.
 cache,k:=scalachamp.NewSourceMutableLookupMap[sourceScallopCallList,*sourceScallopParseResult[A]](ops);if !k{return nil,false}
 tag:=argType();if !tag.known(){return nil,false}
 c:=&sourceScallopConverter[A]{parse:parse,cache:cache,argType:tag};c.self=c;return c,true
}
func(c *sourceScallopConverter[A])known()bool{return c!=nil&&c.self==c&&c.parse!=nil&&c.cache!=nil&&c.argType.known()}
func(c *sourceScallopConverter[A])parseCached(s sourceScallopCallList)(*sourceScallopParseResult[A],bool){
 if !c.known()||!s.Known(){return nil,false}
 v,found,k:=c.cache.Get(s);if !k{return nil,false}
 // Actual mutable.HashMap.get Some on hit, canonical None on miss.
 actual:=sourceoption.None[*sourceScallopParseResult[A]]()
 if found{if !v.known(){return nil,false};actual=sourceoption.Some(v)}
 if actual.IsDefined(){return actual.Get(),true}
 v,k=c.parse(s);if !k||!v.known(){return nil,false}
 // Actual put returns old Option (ignored), never AddOne substitution.
 if _,k=c.cache.Put(s,v);!k{return nil,false};return v,true
}
func sourceScallopFlagParse(s sourceScallopCallList)(*sourceScallopParseResult[bool],bool){
 if !s.Known(){return nil,false}
 if s.IsEmpty(){return sourceScallopRight(sourceoption.None[bool]()),true}
 first:=sourcewriterlist.Head(s);if !first.known(){return nil,false}
 if first.args.IsEmpty()&&sourcewriterlist.DropOne(s).IsEmpty(){return sourceScallopRight(sourceoption.Some(true)),true}
 return sourceScallopLeft[bool]("too many arguments for flag option"),true
}
func sourceScallopStringParse(s sourceScallopCallList)(*sourceScallopParseResult[string],bool){
 if !s.Known(){return nil,false}
 if s.IsEmpty(){return sourceScallopRight(sourceoption.None[string]()),true}
 first:=sourcewriterlist.Head(s);if !first.known(){return nil,false}
 if !first.args.IsEmpty(){
    value:=sourcewriterlist.Head(first.args)
    if sourcewriterlist.DropOne(first.args).IsEmpty()&&sourcewriterlist.DropOne(s).IsEmpty(){
       if !utf8.ValidString(value){return nil,false}
       // Actual identity singleArgConverter successful Try result,
       // actual Right(Some(value)); successful Try carrier below.
       ok:=&sourceScallopTrySuccess[string]{value:sourceScallopRight(sourceoption.Some(value))}
       return ok.value,true
    }
 }
 return sourceScallopLeft[string]("you should provide exactly one argument for this option"),true
}
type sourceScallopTrySuccess[A any]struct{value *sourceScallopParseResult[A]}
// Actual selected converter definitions, singleton DefaultConverters
// module construction/order and general Try/handler/error recovery held.
func newSourceScallopFlagConverter()(*sourceScallopConverter[bool],bool){return newSourceScallopConverter(sourceScallopFlagArgType,sourceScallopFlagParse)}
func newSourceScallopStringConverter()(*sourceScallopConverter[string],bool){return newSourceScallopConverter(sourceScallopSingleArgType,sourceScallopStringParse)}
