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
// Scallop 4.0.4 ScallopConf.performOptionNameGuessing actual selected
// all-explicit-name reflection pipeline; original getMethods witness
// and Java invocation/access effects required, generated renaming held.
package scallop
import("strings";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type SourceScallopReflectMethodArray struct{methods []*SourceScallopReflectMethod}
type SourceScallopReflectionWitness struct{
 concreteMethods func()(*SourceScallopReflectMethodArray,bool)
 baseMethods func()(*SourceScallopReflectMethodArray,bool)
 optionReturnClass *SourceScallopReflectClass
}
func(a *SourceScallopReflectMethodArray)known()bool{
 if a==nil{return false}
 for _,m:=range a.methods{if !m.known(){return false}}
 return true
}
func sourceScallopFilterMethods(a *SourceScallopReflectMethodArray,predicate func(*SourceScallopReflectMethod)(bool,bool))(*SourceScallopReflectMethodArray,bool){
 if !a.known()||predicate==nil{return nil,false}
 out:=&SourceScallopReflectMethodArray{methods:make([]*SourceScallopReflectMethod,0)}
 for _,m:=range a.methods{keep,known:=predicate(m);if !known{return nil,false};if keep{out.methods=append(out.methods,m)}}
 return out,true
}
type sourceScallopMethodOption struct{method *SourceScallopReflectMethod;option SourceScallopReflectedOption}
func(c *sourceScallopConfig)performExplicitNameGuessing(w *SourceScallopReflectionWitness)bool{
 if !c.known()||w==nil||w.concreteMethods==nil||w.baseMethods==nil||w.optionReturnClass==nil||w.optionReturnClass.self!=w.optionReturnClass{return false}
 // Original receiver getMethods before classOf[ScallopConf].getMethods.toSet.
 concrete,known:=w.concreteMethods();if !known||!concrete.known(){return false}
 base,known:=w.baseMethods();if !known||!base.known(){return false}
 ops,known:=scalachamp.NewOps(sourceScallopReflectMethodHash,sourceScallopReflectMethodEqual,sourceScallopReflectMethodSame);if !known{return false}
 builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{return false}
 for _,m:=range base.methods{if !builder.Add(m){return false}}
 excluded:=builder.Result()
 next,known:=sourceScallopFilterMethods(concrete,func(m *SourceScallopReflectMethod)(bool,bool){member,known:=excluded.Contains(m);return !member,known});if !known{return false}
 next,known=sourceScallopFilterMethods(next,func(m *SourceScallopReflectMethod)(bool,bool){return !strings.HasSuffix(m.name.value,"$eq"),true});if !known{return false}
 next,known=sourceScallopFilterMethods(next,func(m *SourceScallopReflectMethod)(bool,bool){return !strings.HasSuffix(m.name.value,"$outer"),true});if !known{return false}
 next,known=sourceScallopFilterMethods(next,func(m *SourceScallopReflectMethod)(bool,bool){return m.returnType==w.optionReturnClass,true});if !known{return false}
 next,known=sourceScallopFilterMethods(next,func(m *SourceScallopReflectMethod)(bool,bool){return len(m.parameterTypes)==0,true});if !known{return false}
 // Actual full Array.map invokes every selected option getter before
 // independent filter; setAccessible before/restore after invocation.
 mapped:=make([]*sourceScallopMethodOption,len(next.methods))
 for i,m:=range next.methods{
  wasAccessible:=m.accessible
  if !wasAccessible&&!m.changeAccess(true){return false}
  if m.invoke==nil{return false}
  opt,known:=m.invoke();if !known||opt==nil{return false}
  if !wasAccessible&&!m.changeAccess(false){return false}
  mapped[i]=&sourceScallopMethodOption{method:m,option:opt}
 }
 generated:=make([]*sourceScallopMethodOption,0)
 for _,pair:=range mapped{
  name,known:=pair.option.Name();if !known{return false}
  if strings.ContainsRune(name,'	'){generated=append(generated,pair)}
 }
 // Original sortBy(-_._2._transformCount), reverse, flatMap on
 // actual empty Array. Generated descriptors are held, no guessed names.
 if len(generated)!=0{return false}
 sorted:=make([]*sourceScallopMethodOption,0)
 reversed:=make([]*sourceScallopMethodOption,0)
 if len(sorted)!=0||len(reversed)!=0{return false}
 // Actual empty flatMap and toMap yields Map0. Its getOrElse defaults
 // are demanded independently in all three subsequent source maps.
 keyOps,known:=scalachamp.NewOps(func(sourceScallopDescriptor)(uint32,bool){return 0,false},sourceScallopDescriptorEqual,func(a,b sourceScallopDescriptor)(bool,bool){return a==b,true});if !known{return false}
 mapOps,known:=scalachamp.NewMapOps(keyOps,sourceScallopDescriptorEqual);if !known{return false}
 optionMap,known:=scalachamp.EmptyMap(mapOps,scalachamp.SmallMapFactory);if !known{return false}
 return c.editBuilder(func(e *sourceScallopBuilder)(*sourceScallopBuilder,bool){
  mapOne:=func(o sourceScallopDescriptor)(sourceScallopDescriptor,bool){return optionMap.GetOrElse(o,func()(sourceScallopDescriptor,bool){return o,true})}
  opts,known:=sourcewriterlist.MapQualified(e.f.opts,mapOne);if !known{return nil,false}
  main,known:=sourcewriterlist.MapQualified(e.f.mainOptions,mapOne);if !known{return nil,false}
  groups,known:=sourcewriterlist.MapQualified(e.f.optionGroups,func(*sourceScallopOptionGroupBinding)(*sourceScallopOptionGroupBinding,bool){return nil,false});if !known{return nil,false}
  fields:=e.f;fields.opts=opts;fields.mainOptions=main;fields.optionGroups=groups
  return sourceNewScallopBuilder(fields)
 })
}
