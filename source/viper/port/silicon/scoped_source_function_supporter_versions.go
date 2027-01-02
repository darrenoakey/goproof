// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceFunctionSupporterEffects struct{self *sourceFunctionSupporterEffects;access func(*FunctionSupporterT)(first,known bool);suffixes *sourceSuffixedIdentifierEffects;factories *sourceSelectedFactoryWitness;modules *sourceAtomicSortModuleWitness}
func(w *sourceFunctionSupporterEffects)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.suffixes.known()&&w.factories.known()&&w.modules!=nil}
func sourceFunctionSupporterModule(w *sourceFunctionSupporterEffects)(*FunctionSupporterT,bool){
 if !w.known(){return nil,false};x:=FunctionSupporter;first,k:=w.access(x);if !k{return nil,false};if first{if x.sourceVersions!=nil{return nil,false};x.sourceVersions=w}
 return x,x.sourceVersions==w
}
func sourceFunctionSupporterKnown(x *FunctionSupporterT,w *sourceFunctionSupporterEffects)bool{return x!=nil&&x==FunctionSupporter&&w.known()&&x.sourceVersions==w}
func sourceFunctionArgsDrop(m *sourceFunArgs,n int32)(sourcewriterlist.List[Sort],sourcewritervec.SourceWriterEffectVector[Sort],bool){
 var list sourcewriterlist.List[Sort];var vector sourcewritervec.SourceWriterEffectVector[Sort]
 if !sourceFunArgsKnown(m){return list,vector,false}
 if m.args.Known(){list=m.args;for n>0&&!list.IsEmpty(){n--;list=list.DropOne()};return list,vector,true}
 vector,k:=sourcewritervec.DropFitting(m.vector,n);return list,vector,k
}
func sourceFunctionSupporterLimited(x *FunctionSupporterT,f *HeapDepFun,w *sourceFunctionSupporterEffects)(*HeapDepFun,bool){
 if !sourceFunctionSupporterKnown(x,w)||!sourceOtherFunKnown(f){return nil,false}
 id,k:=sourceIdentifierWithSuffix(f.Id(),"%","limited",w.suffixes);if !k||!sourceSelectedFactoryModule(HeapDepFunObj,w.factories){return nil,false}
 m:=f.sourceOtherFun.members;return sourceHeapDepFunApply(HeapDepFunObj,&sourceFunArgs{id:id,args:m.args,vector:m.vector,result:f.ResultSort()},w.factories)
}
func sourceFunctionSupporterStateless(x *FunctionSupporterT,f *HeapDepFun,n int32,w *sourceFunctionSupporterEffects)(*Fun,bool){
 if !sourceFunctionSupporterKnown(x,w)||!sourceOtherFunKnown(f){return nil,false}
 id,k:=sourceIdentifierWithSuffix(f.Id(),"%","stateless",w.suffixes);if !k||!sourceSelectedFactoryModule(FunObj,w.factories){return nil,false}
 list,vec,k:=sourceFunctionArgsDrop(f.sourceOtherFun.members,n);if !k{return nil,false};result,k:=sourceAtomicSort("Bool",w.modules);if !k{return nil,false}
 if list.Known(){return sourceFunApply(FunObj,id,list,result,w.factories)};return sourceFunApplyVector(FunObj,id,vec,result,w.factories)
}
func sourceFunctionSupporterPrecondition(x *FunctionSupporterT,f *HeapDepFun,w *sourceFunctionSupporterEffects)(*HeapDepFun,bool){
 if !sourceFunctionSupporterKnown(x,w)||!sourceOtherFunKnown(f){return nil,false}
 id,k:=sourceIdentifierWithSuffix(f.Id(),"%","precondition",w.suffixes);if !k||!sourceSelectedFactoryModule(HeapDepFunObj,w.factories){return nil,false}
 m:=f.sourceOtherFun.members;result,k:=sourceAtomicSort("Bool",w.modules);if !k{return nil,false}
 return sourceHeapDepFunApply(HeapDepFunObj,&sourceFunArgs{id:id,args:m.args,vector:m.vector,result:result},w.factories)
}
func sourceFunctionSupporterFrame(x *FunctionSupporterT,f *HeapDepFun,n int32,precondition bool,w *sourceFunctionSupporterEffects)(*Fun,bool){
 if !sourceFunctionSupporterKnown(x,w)||!sourceOtherFunKnown(f){return nil,false}
 suffix:="frame";if precondition{suffix="precondition%frame"}
 id,k:=sourceIdentifierWithSuffix(f.Id(),"%",suffix,w.suffixes);if !k||!sourceSelectedFactoryModule(FunObj,w.factories){return nil,false}
 snap,k:=sourceAtomicSort("Snap",w.modules);if !k{return nil,false}
 list,vec,k:=sourceFunctionArgsDrop(f.sourceOtherFun.members,n);if !k{return nil,false}
 if list.Known(){list=sourcewriterlist.Cons(snap,list)}else{vec,k=sourcewritervec.PrependOne(vec,snap);if !k{return nil,false}}
 var result Sort
 if precondition{result,k=sourceAtomicSort("Bool",w.modules);if !k{return nil,false}}else{result=f.ResultSort()}
 if list.Known(){return sourceFunApply(FunObj,id,list,result,w.factories)};return sourceFunApplyVector(FunObj,id,vec,result,w.factories)
}
func(x *FunctionSupporterT)requireOrdinaryFunctionSupporter(f *HeapDepFun){if x.sourceVersions!=nil||f!=nil&&f.sourceOtherFun!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source functionSupporter native entry held"})}}
