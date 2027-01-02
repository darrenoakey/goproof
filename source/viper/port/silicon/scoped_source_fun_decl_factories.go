// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala Fun/FunctionDecl/SortDecl selected source factory and eager id.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/silver")
type sourceSelectedFactoryWitness struct{
 self *sourceSelectedFactoryWitness;poolEffects *sourceTrieCtorEffects
 access func(any)(firstInitialization,known bool)
 useFlyweight func()(bool,bool)
}
func(w *sourceSelectedFactoryWitness)known()bool{return w!=nil&&w.self==w&&w.poolEffects.known()&&w.access!=nil&&w.useFlyweight!=nil}
type sourceSelectedFactoryOwner struct{self any;witness *sourceSelectedFactoryWitness;pool *sourceVarTrieMap}
func sourceSelectedFactoryField(actual any)(**sourceSelectedFactoryOwner,bool){switch x:=actual.(type){case *LetObjT:if x==LetObj&&!x.sourceNativeLet{return &x.sourceModule,true};case *CombineObjT:if x==CombineObj&&!x.sourceNativeCombine{return &x.sourceModule,true};case *FirstObjT:if x==FirstObj&&!x.sourceNativeProjection{return &x.sourceModule,true};case *SecondObjT:if x==SecondObj&&!x.sourceNativeProjection{return &x.sourceModule,true};case *SortWrapperObjT:if x==SortWrapperObj&&!x.sourceNativeWrapper{return &x.sourceModule,true};case *ImpliesObjT:if x==ImpliesObj&&!x.sourceNativeImplies{return &x.sourceModule,true};case *DistinctObjT:if x==DistinctObj{return &x.sourceModule,true};case *AndObjT:if x==AndObj{return &x.sourceModule,true};case *QuantificationObjT:if x==QuantificationObj{return &x.sourceModule,true};case *BuiltinEqualsObjT:if x==BuiltinEqualsObj{return &x.sourceModule,true};case *CustomEqualsObjT:if x==CustomEqualsObj{return &x.sourceModule,true};case *FunObjT:if x==FunObj{return &x.sourceModule,true};case *AppObjT:if x==AppObj{return &x.sourceModule,true};case *IntLiteralObjT:if x==IntLiteralObj{return &x.sourceModule,true};case *HeapDepFunObjT:if x==HeapDepFunObj{return &x.sourceModule,true};case *DomainFunObjT:if x==DomainFunObj{return &x.sourceModule,true};case *SMTFunObjT:if x==SMTFunObj{return &x.sourceModule,true};case *FunctionDeclObjT:if x==FunctionDeclObj{return &x.sourceModule,true};case *SortDeclObjT:if x==SortDeclObj{return &x.sourceModule,true}};return nil,false}
func sourceSelectedFactoryKnown(actual any,w *sourceSelectedFactoryWitness)bool{
 field,k:=sourceSelectedFactoryField(actual);if !k||!w.known()||*field==nil{return false};o:=*field
 return o.self==actual&&o.witness==w&&o.pool!=nil&&o.pool.effects==w.poolEffects&&sourceVarTrieMapInitiallyKnown(o.pool)
}
func sourceSelectedFactoryModule(actual any,w *sourceSelectedFactoryWitness)bool{
 if _,k:=actual.(*QuantificationObjT);k{return false} // original remaining eager fields must be completed
 field,k:=sourceSelectedFactoryField(actual);if !k||!w.known(){return false}
 first,k:=w.access(actual);if !k{return false}
 if first{if *field!=nil{return false};pool,k:=sourceNewVarTrieMap(w.poolEffects);if !k{return false};*field=&sourceSelectedFactoryOwner{actual,w,pool}}
 return sourceSelectedFactoryKnown(actual,w)
}
func sourceSelectedFactoryNativeGuard(o *sourceSelectedFactoryOwner){if o!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source selected flyweight module native pool held"})}}
func sourceFunApply(module *FunObjT,id Identifier,args sourcewriterlist.List[Sort],result Sort,w *sourceSelectedFactoryWitness)(*Fun,bool){
 if !sourceSelectedFactoryKnown(module,w){return nil,false};tuple:=&sourceFunArgs{id:id,args:args,result:result}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateFun(tuple)
}
func sourceFunApplyOne(module *FunObjT,id Identifier,arg,result Sort,w *sourceSelectedFactoryWitness)(*Fun,bool){
 // Original GenericFunctionCompanion.apply overload singleton Seq then
 // actual apply(id,args,result) independent tuple.
 return sourceFunApply(module,id,sourcewriterlist.Literal(arg),result,w)
}
type sourceFunctionDeclOwner struct{self *FunctionDecl;function Function;id Identifier}
type sourceSortDeclOwner struct{self *SortDecl;sort Sort;id Identifier}
func sourceActualCreateFunctionDecl(f Function)(*FunctionDecl,bool){
 if _,k:=sourceFunctionArgumentOwner(f);!k{return nil,false};x:=&FunctionDecl{func_:f}
 // Original eager id is actual function.id before equalityDefiningMembers.
 id:=f.Id();x.initCF(x,f);x.sourceFunctionDecl=&sourceFunctionDeclOwner{x,f,id};return x,true
}
func sourceActualCreateSortDecl(sort Sort)(*SortDecl,bool){
 if !sourceSortKnown(sort){return nil,false};x:=&SortDecl{sort:sort}
 // Original eager id demand (can be a fresh def id), then equalityDefiningMembers.
 id:=sort.Id();if _,k:=sourceIdentifierStringValue(id);!k{return nil,false};x.initCF(x,sort);x.sourceSortDecl=&sourceSortDeclOwner{x,sort,id};return x,true
}
func sourceFunctionDeclKnown(x *FunctionDecl)bool{
 if x==nil||x.sourceFunctionDecl==nil||x.sourceFunctionDecl.self!=x||x.func_!=x.sourceFunctionDecl.function||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=x.func_{return false}
 o,k:=sourceFunctionArgumentOwner(x.func_);return k&&x.sourceFunctionDecl.id==o.id
}
func sourceSortDeclKnown(x *SortDecl)bool{
 if x==nil||x.sourceSortDecl==nil||x.sourceSortDecl.self!=x||x.sourceSortDecl.sort!=x.sort||!sourceSortKnown(x.sort)||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=x.sort{return false};_,k:=sourceIdentifierStringValue(x.sourceSortDecl.id);return k
}
func(x *FunctionDecl)requireSourceFunctionDecl(){if !sourceFunctionDeclKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionDecl owner unavailable"})}}
func(x *SortDecl)requireSourceSortDecl(){if !sourceSortDeclKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortDecl owner unavailable"})}}
func(x *FunctionDecl)requireOrdinaryFunctionDecl(){if x.sourceFunctionDecl!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionDecl native product/equality held"})}}
func(x *SortDecl)requireOrdinarySortDecl(){if x.sourceSortDecl!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortDecl native product/equality held"})}}
func sourceFunctionDeclApply(module *FunctionDeclObjT,f Function,w *sourceSelectedFactoryWitness)(*FunctionDecl,bool){if !sourceSelectedFactoryKnown(module,w){return nil,false};fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateFunctionDecl(f)}
func sourceSortDeclApply(module *SortDeclObjT,sort Sort,w *sourceSelectedFactoryWitness)(*SortDecl,bool){if !sourceSelectedFactoryKnown(module,w){return nil,false};fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateSortDecl(sort)}
func sourceFunApplyVector(module *FunObjT,id Identifier,args sourcewritervec.SourceWriterEffectVector[Sort],result Sort,w *sourceSelectedFactoryWitness)(*Fun,bool){
 if !sourceSelectedFactoryKnown(module,w){return nil,false};tuple:=&sourceFunArgs{id:id,vector:args,result:result}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateFun(tuple)
}
