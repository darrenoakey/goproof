// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala27–31 and155–168.
package silver
import("strconv";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
type sourceNestedPredicatesOwner struct{self NestedPredicates;base *NestedPredicatesBase;used *scalachamp.SourceDistinctSet[string];nested sourceoption.Option[*DomainFunc]}
func sourceInitNestedPredicates(b *NestedPredicatesBase,self NestedPredicates)bool{
 if b==nil||self==nil||b.sourceNested!=nil||b.nestedPredicatesSelf!=nil||b.usedPredicateInstanceVariables!=nil{return false}
 t,ok:=self.(*Trafo);if !ok||&t.NestedPredicatesBase!=b{return false}
 if _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);!k{return false}
 b.nestedPredicatesSelf=self
 ops,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,true});if !k{return false}
 // Original mutable.Set[String]() empty varargs before later
 // independent lazy nestedFunc and addNestedPredicateInformation.
 used,k:=scalachamp.NewSourceListMutableSet(0,func()(string,bool,bool){return "",false,true},ops);if !k{return false}
 b.sourceNested=&sourceNestedPredicatesOwner{self:self,base:b,used:used}
 return true
}
func sourceNestedPredicatesFields(b *NestedPredicatesBase)(*sourceNestedPredicatesOwner,bool){
 if b==nil||b.sourceNested==nil||b.usedPredicateInstanceVariables!=nil{return nil,false}
 o:=b.sourceNested;t,ok:=o.self.(*Trafo)
 if !ok||&t.NestedPredicatesBase!=b||o.base!=b||b.nestedPredicatesSelf!=o.self||o.used==nil{return nil,false}
 _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);return o,k
}
func sourceNestedPredicateFunction(b *NestedPredicatesBase)(sourceoption.Option[*DomainFunc],bool){
 no:=sourceoption.None[*DomainFunc]()
 o,k:=sourceNestedPredicatesFields(b);if !k{return no,false}
 _,k=b.nestedFunc.GetQualified(func()(rt.Option[*DomainFunc],bool){
   opt,k:=sourceTerminationDomainFunctionOption(o.self.Program(),"nestedPredicates");if !k{return rt.None[*DomainFunc](),false}
   o.nested=opt;return sourceFrontendNativeOption(opt),true
 },func(v rt.Option[*DomainFunc])bool{return sourceFrontendOptionMatches(o.nested,v)})
 if !k{return no,false};return o.nested,true
}
func sourceNestedContainsPredicateInstances(dc *DecreasesSpecification)(bool,bool){
 o,k:=sourceDecreasesSpecificationFields(dc);if !k{return false,false}
 if o.tuple.IsEmpty(){return false,true}
 d,k:=sourceDecreasesFields(o.tuple.Get());if !k{return false,false}
 test:=func(e Exp)(bool,bool){
   if !sourcePureFunctionNodeOwned(e){return false,false}
   // Original e.isSubtype(PredicateInstance.getType) evaluates fresh
   // argument before reading e.typ in Typed.isSubtype.
   target,k:=sourcePredicateInstanceType();if !k{return false,false}
   return sourceSingletonDomainSubtype(e.Typ(),target)
 }
 if d.tuple.list.Known(){for rest:=d.tuple.list;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){yes,k:=test(sourcewriterlist.Head(rest));if !k||yes{return yes,k}}}else{
   for i:=0;i<d.tuple.vector.Len();i++{yes,k:=test(d.tuple.vector.At(i));if !k||yes{return yes,k}}
 }
 return false,true
}
func sourceNestedUniqueLocalVar(b *NestedPredicatesBase,name string)(string,bool){
 o,k:=sourceNestedPredicatesFields(b);if !k{return "",false}
 i:=int32(0);newName:=name
 for{present,k:=o.used.Contains(newName);if !k{return "",false};if !present{break};newName=name+strconv.FormatInt(int64(i),10);i++}
 _,k=o.used.Add(newName);return newName,k
}
