// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Type.scala lazy typeVariables and Types.scala21–27 selected
// direct TypeVar and atomic types for termination domain signatures.
package silver
import "gobra-direct/viper/deps/scalachamp"
type sourceTypeVariableResult struct{self Type;set scalachamp.Set[*TypeVar]}
func sourceSelectedTypeVariableInput(t Type)bool{
 if !sourcePureFunctionNodeOwned(t){return false}
 switch x:=t.(type){case *TypeVar:return sourceDomainTypeKeyKnown(x);case AtomicType:return t==Int||t==Bool||t==Perm||t==Ref||t==Wand||t==InternalTypeObj}
 return false
}
func sourceSelectedTypeVariables(t Type)(scalachamp.Set[*TypeVar],bool){
 var no scalachamp.Set[*TypeVar]
 if !sourceSelectedTypeVariableInput(t){return no,false}
 base,k:=t.(interface{sourceTypeBase()*TypeBase});if !k{return no,false};b:=base.sourceTypeBase()
 raw,k:=b.typeVariables.GetQualified(func()(any,bool){
   ops,k:=sourceDomainTypeKeyOps();if !k{return nil,false}
   var result scalachamp.Set[*TypeVar]
   if v,k:=t.(*TypeVar);k{
      builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!builder.Add(v){return nil,false}
      result=builder.Result()
   }else{var k bool;result,k=scalachamp.Empty(ops,scalachamp.SetFactory);if !k{return nil,false}}
   out:=&sourceTypeVariableResult{t,result};b.sourceTypeVars=out;return out,true
 },func(v any)bool{
   out,k:=v.(*sourceTypeVariableResult);if !k||out==nil||b.sourceTypeVars!=out||out.self!=t||!out.set.Valid()||out.set.Factory()!=scalachamp.SetFactory{return false}
   if tv,k:=t.(*TypeVar);k{return out.set.Len()==1&&out.set.Each(func(v *TypeVar)bool{return v==tv})}
   return out.set.Len()==0
 });if !k{return no,false}
 return raw.(*sourceTypeVariableResult).set,true
}
