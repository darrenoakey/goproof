// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala253–265.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceMethodContextOwner struct{self *MContext;outer *MethodCheckBase;method *Method;name string;recursive scalachamp.Set[*Method]}
func sourceNewMethodContext(b *MethodCheckBase,m *Method,factory *sourceMethodGraphFactory)(*MContext,bool){
 if _,k:=sourceMethodCheckFields(b);!k||!sourceMethodGraphKeyKnown(m)||factory==nil{return nil,false}
 // Actual MethodContext inherited nestedRequired=false, then
 // original case-class method.name and independent SCC find.get.
 x:=&MContext{method:m};x.nestedRequired=false
 x.methodName=m.Name()
 all,k:=sourceMethodCheckSCCs(b,factory);if !k||!all.Known(){return nil,false}
 found,k:=sourcewriterlist.FindQualified(all,func(set scalachamp.Set[*Method])(bool,bool){
    if !set.Valid(){return false,false};return set.Contains(m)
 });if !k||found.IsEmpty(){return nil,false}
 x.sourceMethodContext=&sourceMethodContextOwner{x,b,m,x.methodName,found.Get()}
 _,k=sourceMethodContextFields(x);return x,k
}
func sourceMethodContextFields(x *MContext)(*sourceMethodContextOwner,bool){
 if x==nil||x.sourceMethodContext==nil{return nil,false}
 o:=x.sourceMethodContext
 if o.self!=x||o.method!=x.method||o.name!=x.methodName||!sourceMethodGraphKeyKnown(o.method)||!o.recursive.Valid(){return nil,false}
 _,k:=sourceMethodCheckFields(o.outer);return o,k
}
func sourceBindMethodGraphWitness(t *Trafo,factory *sourceMethodGraphFactory)bool{
 o,k:=sourceTrafoFields(t);if !k||factory==nil||factory.construct==nil||factory.present==nil||o.transformed.IsDefined(){return false}
 if o.methodGraph!=nil{return o.methodGraph==factory}
 o.methodGraph=factory;return true
}
