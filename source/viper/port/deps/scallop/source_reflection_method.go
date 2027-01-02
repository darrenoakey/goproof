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
// JDK21 selected Method.equals/hashCode for ScallopConf name guessing.
// Oracle and/or affiliates GPL-2.0 Classpath exception; publication hold.
// Actual reflection getMethods metadata/witness construction held.
package scallop
import("unicode/utf8";"gobra-direct/viper/deps/scalavalue")
// Actual Class identity and interned method-name String identity remain
// retained opaque source owners; no name-based identity fabrication.
type SourceScallopReflectClass struct{
 self *SourceScallopReflectClass
 name string
}
type SourceScallopReflectName struct{
 self *SourceScallopReflectName
 value string
}
type SourceScallopReflectedOption interface{Name()(string,bool)}
type SourceScallopReflectMethod struct{
 self *SourceScallopReflectMethod
 declaring *SourceScallopReflectClass
 name *SourceScallopReflectName
 returnType *SourceScallopReflectClass
 parameterTypes []*SourceScallopReflectClass
 accessible bool
 invoke func()(SourceScallopReflectedOption,bool)
 setAccessible func(bool)bool
}
func(m *SourceScallopReflectMethod)known()bool{
 if m==nil||m.self!=m||m.declaring==nil||m.declaring.self!=m.declaring||!utf8.ValidString(m.declaring.name)||m.name==nil||m.name.self!=m.name||!utf8.ValidString(m.name.value)||
 m.returnType==nil||m.returnType.self!=m.returnType{return false}
 for _,p:=range m.parameterTypes{if p==nil||p.self!=p{return false}}
 return true
}
func sourceScallopReflectMethodHash(m *SourceScallopReflectMethod)(uint32,bool){
 if !m.known(){return 0,false}
 a,known:=scalavalue.ScalaUTF16StringHash(m.declaring.name);if !known{return 0,false}
 b,known:=scalavalue.ScalaUTF16StringHash(m.name.value);if !known{return 0,false}
 return a^b,true
}
func sourceScallopReflectMethodEqual(a,b *SourceScallopReflectMethod)(bool,bool){
 if !a.known()||!b.known(){return false,false}
 // Original getDeclaringClass and interned getName reference equality.
 if a.declaring!=b.declaring||a.name!=b.name{return false,true}
 if a.returnType!=b.returnType{return false,true}
 if len(a.parameterTypes)!=len(b.parameterTypes){return false,true}
 for i,p:=range a.parameterTypes{if p!=b.parameterTypes[i]{return false,true}}
 return true,true
}
func sourceScallopReflectMethodSame(a,b *SourceScallopReflectMethod)(bool,bool){
 if !a.known()||!b.known(){return false,false}
 return a==b,true
}
func(m *SourceScallopReflectMethod)changeAccess(value bool)bool{
 if !m.known()||m.setAccessible==nil||!m.setAccessible(value){return false}
 m.accessible=value;return true
}
