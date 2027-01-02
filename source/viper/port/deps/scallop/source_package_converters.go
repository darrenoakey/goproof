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
// Scallop 4.0.4 package.scala actual package-object eager converters
// after DefaultConverters trait. Typed qualified deferred constructor
// callbacks for Java objects; no native path or URL substitute.
package scallop
import("gobra-direct/viper/deps/sourcewriterlist")
type sourceScallopInvalidPathException struct{message string}
type sourceScallopMalformedURLException struct{message string}
type sourceScallopURISyntaxException struct{message string}
func sourceScallopPathError[A any](err any)(*sourceScallopParseResult[A],bool){
 e,ok:=err.(*sourceScallopInvalidPathException);if !ok||e==nil{return nil,false}
 return sourceScallopLeft[A]("bad Path, "+e.message),true
}
func sourceScallopURLError[A any](err any)(*sourceScallopParseResult[A],bool){
 e,ok:=err.(*sourceScallopMalformedURLException);if !ok||e==nil{return nil,false}
 return sourceScallopLeft[A]("bad URL, "+e.message),true
}
func sourceScallopURIError[A any](err any)(*sourceScallopParseResult[A],bool){
 e,ok:=err.(*sourceScallopURISyntaxException);if !ok||e==nil{return nil,false}
 return sourceScallopLeft[A]("bad URI, "+e.message),true
}
type sourceScallopJavaConstructorCallbacks[F,P,U,R any]struct{
 newFile sourceScallopConversion[F]
 getPath sourceScallopConversion[P]
 newURL sourceScallopConversion[U]
 newURI sourceScallopConversion[R]
}
type sourceScallopPackageConverters[F,P,U,R any]struct{
 trait *sourceScallopDefaultTrait
 fileConverter *sourceScallopConverter[F]
 fileListConverter *sourceScallopConverter[sourcewriterlist.List[F]]
 pathConverter *sourceScallopConverter[P]
 pathListConverter *sourceScallopConverter[sourcewriterlist.List[P]]
 urlConverter *sourceScallopConverter[U]
 uriConverter *sourceScallopConverter[R]
}
func newSourceScallopPackageConverters[F,P,U,R any](trait *sourceScallopDefaultTrait,ctor sourceScallopJavaConstructorCallbacks[F,P,U,R])(*sourceScallopPackageConverters[F,P,U,R],bool){
 if trait==nil||!trait.tallyConverter.known()||ctor.newFile==nil||ctor.getPath==nil||ctor.newURL==nil||ctor.newURI==nil{return nil,false}
 p:=&sourceScallopPackageConverters[F,P,U,R]{trait:trait}
 var known bool
 // The original creates separate lambda occurrences for File single/list
 // and Paths.get single/list; none are called by construction.
 p.fileConverter,known=sourceScallopSingleArgConverter(func(s string)(F,bool){return ctor.newFile(s)},sourceScallopEmptyHandler[F]());if !known{return nil,false}
 p.fileListConverter,known=sourceScallopListArgConverter(func(s string)(F,bool){return ctor.newFile(s)});if !known{return nil,false}
 p.pathConverter,known=sourceScallopSingleArgConverter(func(s string)(P,bool){return ctor.getPath(s)},func(err any)(*sourceScallopParseResult[P],bool){return sourceScallopPathError[P](err)});if !known{return nil,false}
 p.pathListConverter,known=sourceScallopListArgConverter(func(s string)(P,bool){return ctor.getPath(s)});if !known{return nil,false}
 p.urlConverter,known=sourceScallopSingleArgConverter(func(s string)(U,bool){return ctor.newURL(s)},func(err any)(*sourceScallopParseResult[U],bool){return sourceScallopURLError[U](err)});if !known{return nil,false}
 p.uriConverter,known=sourceScallopSingleArgConverter(func(s string)(R,bool){return ctor.newURI(s)},func(err any)(*sourceScallopParseResult[R],bool){return sourceScallopURIError[R](err)});if !known{return nil,false}
 return p,true
}
