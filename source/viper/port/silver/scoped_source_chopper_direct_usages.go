// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Edges.directUsages Chopper.scala963–985.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceChopperSeqFlatMap[A,B any](receiver SourceDomainSeq[A],f func(A)(SourceDomainSeq[B],bool))(SourceDomainSeq[B],bool){
 var no SourceDomainSeq[B]
 if !receiver.known()||f==nil{return no,false}
 if receiver.list.Known(){
    out,k:=sourcewriterlist.FlatMapSeq(receiver.list,func(a A)(sourcewriterlist.List[B],sourcewritervec.SourceWriterEffectVector[B],bool){
       v,k:=f(a);return v.list,v.vector,k&&v.known()
    });return SourceDomainSeqList(out),k
 }
 var values []B
 for i:=0;i<receiver.vector.Len();i++{
    v,k:=f(receiver.vector.At(i));if !k||!v.known(){return no,false}
    if v.list.Known(){v.list.Each(func(e B){values=append(values,e)})}else{for j:=0;j<v.vector.Len();j++{values=append(values,v.vector.At(j))}}
 }
 out,k:=sourcewritervec.BuildFrom(receiver.vector,values);return SourceDomainSeqVector(out),k
}
func sourceChopperUsageTypeArguments(t Type)(SourceDomainSeq[Type],bool){
 var no SourceDomainSeq[Type]
 if !sourcePureFunctionNodeOwned(t){return no,false}
 switch x:=t.(type){
 case *DomainType:
    switch sourceDomainTypeFamily(x){
    case 1:return SourceDomainSeqList(sourceEmptyDomainTypeArguments(x)),true
    case 2:return SourceDomainSeqList(sourceDomainTypeArguments(x)),true
    case 3:return SourceDomainSeqVector(sourceVectorDomainTypeArguments(x)),true
    case 4:return SourceDomainSeqList(sourceListDomainTypeArguments(x)),true
    }
 case *SeqType,*SetType,*MultisetType,*MapType:
    if !sourceSilverCollectionKnown(t){return no,false};return SourceDomainSeqList(sourceSilverCollectionArguments(t)),true
 }
 return no,false
}
func sourceChopperUsagesInType(t Type,active map[Type]bool)(SourceDomainSeq[Type],bool){
 var no SourceDomainSeq[Type]
 if !sourcePureFunctionNodeOwned(t)||active[t]{return no,false}
 active[t]=true;defer delete(active,t)
 // Original t +: (typeArguments.flatMap(usagesInType) or Seq.empty).
 var suffix SourceDomainSeq[Type]
 if _,k:=t.(GenericType);k{
    args,k:=sourceChopperUsageTypeArguments(t);if !k{return no,false}
    suffix,k=sourceChopperSeqFlatMap(args,func(c Type)(SourceDomainSeq[Type],bool){return sourceChopperUsagesInType(c,active)});if !k{return no,false}
 }else{
    if _,k:=SourceMeasureTypeTag(t);!k{return no,false}
    suffix=SourceDomainSeqList(sourcewriterlist.Nil[Type]())
 }
 if suffix.list.Known(){return SourceDomainSeqList(sourcewriterlist.Cons(t,suffix.list)),true}
 // Actual logical Vector.prepended new positive result.
 values:=make([]Type,0,suffix.vector.Len()+1);values=append(values,t)
 for i:=0;i<suffix.vector.Len();i++{values=append(values,suffix.vector.At(i))}
 v,k:=sourcewritervec.BuildFrom(suffix.vector,values);return SourceDomainSeqVector(v),k
}
func sourceChopperTypeUsage(t Type)(SourceDomainSeq[Vertex],bool){
 var no SourceDomainSeq[Vertex]
 all,k:=sourceChopperUsagesInType(t,make(map[Type]bool));if !k{return no,false}
 if all.list.Known(){
    out,k:=sourcewriterlist.CollectQualified(all.list,func(t Type)(Vertex,bool,bool){
       d,k:=t.(*DomainType);if !k{return nil,false,true}
       vertex,k:=sourceChopperNewDomainVertex(d);return vertex,k,k
    })
    return SourceDomainSeqList(out),k
 }
 v,k:=sourcewritervec.CollectQualified(all.vector,func(t Type)(Vertex,bool,bool){
    d,k:=t.(*DomainType);if !k{return nil,false,true}
    vertex,k:=sourceChopperNewDomainVertex(d);return vertex,k,k
 });return SourceDomainSeqVector(v),k
}
func sourceChopperDirectUsagesDefined(n Node)bool{
 switch n.(type){case *MethodCall,*FuncApp,*DomainFuncApp,*BackendFuncApp,*PredicateAccess,*Unfold,*Fold,*Unfolding,*FieldAccess,Type:return true}
 return false
}
func sourceChopperDirectUsagesApply(n Node)(SourceDomainSeq[Vertex],bool){
 var no SourceDomainSeq[Vertex]
 if !sourcePureFunctionNodeOwned(n){return no,false}
 one:=func(kind uint8,name string)(SourceDomainSeq[Vertex],bool){
    v,k:=sourceChopperNamedVertex(kind,name);if !k{return no,false}
    return SourceDomainSeqList(sourcewriterlist.Literal[Vertex](v)),true
 }
 body:=func(pap *PredicateAccessPredicate)(SourceDomainSeq[Vertex],bool){
    if _,k:=ScopedSourceAccessPermissionOption(pap);!k{return no,false}
    loc,k:=pap.Loc().(*PredicateAccess);if !k{return no,false}
    if _,k:=sourceProgramPredicateAppArgs(loc);!k{return no,false}
    return one(5,loc.PredicateName())
 }
 switch x:=n.(type){
 case *MethodCall:if _,_,k:=sourceProgramMethodActualFields(x);!k{return no,false};return one(2,x.MethodName())
 case *FuncApp:
    if _,k:=sourceProgramFunctionAppArgs(x);!k{return no,false}
    annotation,k:=sourcePluginUniqueInfo[*AnnotationInfo](x.Info(),make(map[*ConsInfo]bool));if !k{return no,false}
    if annotation.IsDefined(){reveal,k:=annotation.Get().ScopedSourceMap1Contains("reveal");if !k{return no,false};if reveal{return one(3,x.Funcname())}}
    return one(4,x.Funcname())
 case *DomainFuncApp:if !sourceParsedProductAdmitted(x){return no,false};return one(9,x.Funcname())
 case *BackendFuncApp:if _,k:=sourceBackendAppFields(x);!k{return no,false};return one(9,x.Funcname())
 case *PredicateAccess:if _,k:=sourceProgramPredicateAppArgs(x);!k{return no,false};return one(6,x.PredicateName())
 case *Unfold:return body(x.Acc())
 case *Fold:return body(x.Acc())
 case *Unfolding:return body(x.Acc())
 case *FieldAccess:
    field:=x.Field();if !sourcePureFunctionNodeOwned(field){return no,false};return one(7,field.Name())
 case Type:return sourceChopperTypeUsage(x)
 }
 return no,false
}
