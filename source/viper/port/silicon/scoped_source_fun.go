// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala Fun/GenericFunction and selected List factory.
package silicon
import("strings";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/silver";"gobra-direct/viper/rt")
type sourceFunArgs struct{id Identifier;args sourcewriterlist.List[Sort];result Sort;vector sourcewritervec.SourceWriterEffectVector[Sort]}
type sourceFunOwner struct{self *Fun;members *sourceFunArgs;stringKnown bool}
func sourceFunArgsKnown(a *sourceFunArgs)bool{
 if a==nil||a.args.Known()==a.vector.Known()||!sourceSortKnown(a.result){return false}
 if a.args.Known(){if !sourcewriterlist.Forall(a.args,sourceSortKnown){return false}}else{
  if a.vector.Len()>32{return false};for i:=0;i<a.vector.Len();i++{if !sourceSortKnown(a.vector.At(i)){return false}}
 }
 _,k:=sourceIdentifierStringValue(a.id);return k
}
func(a *sourceFunArgs)values()[]Sort{if a.args.Known(){return a.args.Values()};return a.vector.Values()}
func(a *sourceFunArgs)len()int{if a.args.Known(){return a.args.Len()};return a.vector.Len()}

func sourceActualCreateFun(args *sourceFunArgs)(*Fun,bool){
 if !sourceFunArgsKnown(args){return nil,false}
 x:=&Fun{id:args.id,argSorts:args.values(),resultSort:args.result}
 // Original GenericFunction eager independent tuple after primary.
 members:=&sourceFunArgs{id:args.id,args:args.args,result:args.result,vector:args.vector};x.initCF(x,members);x.sourceFun=&sourceFunOwner{self:x,members:members};return x,true
}
func sourceFunKnown(x *Fun)bool{
 if x==nil||x.sourceFun==nil{return false};o:=x.sourceFun
 if o.self!=x||!sourceFunArgsKnown(o.members)||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||x.id!=o.members.id||x.resultSort!=o.members.result||len(x.argSorts)!=o.members.len(){return false}
 if o.members.args.Known(){i:=0;return sourcewriterlist.Forall(o.members.args,func(v Sort)bool{same:=v==x.argSorts[i];i++;return same})};for i:=0;i<o.members.vector.Len();i++{if o.members.vector.At(i)!=x.argSorts[i]{return false}};return true
}
func(x *Fun)requireSourceFun(){if !sourceFunKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Fun owner unavailable"})}}
func(x *Fun)requireOrdinaryFun(){if x.sourceFun!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Fun native product/copy held"})}}
func sourceFunString(x *Fun)(string,bool){
 if !sourceFunKnown(x){return "",false};o:=x.sourceFun
 return sourceGenericFunctionString(o.members,&x.toString,&o.stringKnown)
}
func sourceGenericFunctionString(members *sourceFunArgs,lazy *rt.Lazy[string],known *bool)(string,bool){
 return lazy.GetQualified(func()(string,bool){
  // Original if argSorts.isEmpty before interpolation; actual id
  // String then complete mkString (when nonempty) then result String.
  empty:=false;if members.args.Known(){empty=members.args.IsEmpty()}else{empty=members.vector.Len()==0};id,k:=sourceIdentifierStringValue(members.id);if !k{return "",false}
  var middle strings.Builder
  if !empty{
   if members.args.Known(){rest:=members.args;first:=true;for !rest.IsEmpty(){if !first{middle.WriteString(" x ")};v,k:=sourceSortString(rest.Head());if !k{return "",false};first=false;middle.WriteString(v);rest=rest.DropOne()}}else{
    it,k:=sourcewritervec.NewSourceFittingVectorIterator(members.vector);if !k{return "",false}
    first:=true
    for{more,k:=it.HasNext();if !k{return "",false};if !more{break};if !first{middle.WriteString(" x ")};s,k:=it.Next();if !k{return "",false};v,k:=sourceSortString(s);if !k{return "",false};first=false;middle.WriteString(v)}
   }
  }
  result,k:=sourceSortString(members.result);if !k{return "",false};*known=true
  if empty{return id+": "+result,true};return id+": "+middle.String()+" -> "+result,true
 },func(string)bool{return *known})
}
func sourceFunNativeInputs(id Identifier,args []Sort,result Sort){
 if sourceIdentifierMarked(id)||sourceSortMarked(result){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Fun native constructor held"})};for _,s:=range args{if sourceSortMarked(s){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Fun native args held"})}}
}

func sourceFunInputMarked(f Function)bool{switch x:=f.(type){case *Fun:return x!=nil&&x.sourceFun!=nil;case *Var:return x!=nil&&x.sourceVar!=nil;case *HeapDepFun:return x!=nil&&x.sourceOtherFun!=nil;case *DomainFun:return x!=nil&&x.sourceOtherFun!=nil;case *SMTFun:return x!=nil&&x.sourceOtherFun!=nil};return false}
