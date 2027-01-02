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
// Scallop 4.0.4 actual package-object module constructor order:
// DefaultConverters trait all eager fields before six package vals.
// Selected source module with deferred qualified Java constructor and
// Duration callbacks. No arbitrary native converter promotion.
package scallop
import "gobra-direct/viper/rt"
var sourceScallopPackageModuleCell rt.Lazy[any]
func sourceScallopPackageModuleValue[F,P,U,R any](ctor sourceScallopJavaConstructorCallbacks[F,P,U,R],durationModule func()(*sourceScallopDurationModule,bool))(*sourceScallopPackageConverters[F,P,U,R],bool){
 if ctor.newFile==nil||ctor.getPath==nil||ctor.newURL==nil||ctor.newURI==nil||durationModule==nil{return nil,false}
 value,known:=sourceScallopPackageModuleCell.GetQualified(func()(any,bool){
  first,known:=newSourceScallopDefaultPrefix();if !known{return nil,false}
  integral,known:=newSourceScallopIntegralPrefix(first);if !known{return nil,false}
  floats,known:=newSourceScallopFloatPrefix(integral);if !known{return nil,false}
  bigs,known:=newSourceScallopBigDurationPrefix(floats,durationModule);if !known{return nil,false}
  trait,known:=newSourceScallopDefaultTrait(bigs);if !known{return nil,false}
  return newSourceScallopPackageConverters(trait,ctor)
 },func(v any)bool{
  p,ok:=v.(*sourceScallopPackageConverters[F,P,U,R]);if !ok||p==nil||p.trait==nil{return false}
  return p.fileConverter.known()&&p.fileListConverter.known()&&p.pathConverter.known()&&p.pathListConverter.known()&&p.urlConverter.known()&&p.uriConverter.known()
 })
 if !known{return nil,false}
 p,ok:=value.(*sourceScallopPackageConverters[F,P,U,R])
 return p,ok&&p!=nil
}
func(p *sourceScallopPackageConverters[F,P,U,R])selectedFlagString()(*sourceScallopConverter[bool],*sourceScallopConverter[string],bool){
 if p==nil{return nil,nil,false}
 // Only this exact published module, not a standalone constructed
 // prefix or an alternate instance, can qualify flag identity.
 value,known:=sourceScallopPackageModuleCell.GetQualified(func()(any,bool){return nil,false},func(v any)bool{return v==p})
 if !known||value!=p{return nil,nil,false}
 if p.trait==nil||p.trait.prefix==nil||p.trait.prefix.prefix==nil||p.trait.prefix.prefix.prefix==nil||p.trait.prefix.prefix.prefix.prefix==nil{return nil,nil,false}
 head:=p.trait.prefix.prefix.prefix.prefix
 if !head.flagConverter.known()||!head.stringConverter.known(){return nil,nil,false}
 return head.flagConverter,head.stringConverter,true
}
