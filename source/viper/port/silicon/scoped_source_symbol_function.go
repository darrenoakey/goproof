// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceSymbolFunctionEffects struct{
 self *sourceSymbolFunctionEffects;converter *DefaultSymbolConverterImpl;sorts *sourceSymbolSortFactory
 config func()(*Config,bool)
 maskMode func(*Config)(*scallop.SourceScallopOption[bool],bool)
 ids *sourceIdentifierModuleWitness
 factories *sourceSelectedFactoryWitness
 modules *sourceAtomicSortModuleWitness
}
func(w *sourceSymbolFunctionEffects)known(c *DefaultSymbolConverterImpl)bool{return w!=nil&&w.self==w&&w.converter==c&&w.sorts.known(c)&&w.config!=nil&&w.maskMode!=nil&&w.ids.known()&&w.factories.known()&&w.modules!=nil}
func sourceSymbolConverterToFunction(c *DefaultSymbolConverterImpl,f *silver.Function,program *silver.Program,w *sourceSymbolFunctionEffects)(*HeapDepFun,bool){
 if !w.known(c)||f==nil{return nil,false}
 config,k:=w.config();if !k||config==nil{return nil,false};option,k:=w.maskMode(config);if !k||option==nil{return nil,false};mode,k:=option.ToOption();if !k||mode.IsEmpty()||mode.Get(){return nil,false} // actual mask resources branch held
 // Original value-argument right-associative Snap +: (formals.map.typ.map.toSort)
 // first evaluates left Snap, then receiver's two complete independent maps.
 snap,k:=sourceAtomicSort("Snap",w.modules);if !k{return nil,false}
 formals,k:=silver.ScopedSourceSiliconFunctionFormals(f);if !k{return nil,false}
 types,k:=silver.ScopedSourceSiliconMapSeq(formals,func(arg *silver.LocalVarDecl)(silver.Type,bool){return arg.Typ(),true});if !k{return nil,false}
 sorts,k:=silver.ScopedSourceSiliconMapSeq(types,func(t silver.Type)(Sort,bool){return sourceSymbolConverterToSort(c,t,w.sorts)});if !k{return nil,false}
 var args sourcewriterlist.List[Sort];var vector sourcewritervec.SourceWriterEffectVector[Sort]
 if l,ok:=silver.ScopedSourceSiliconDomainSeqList(sorts);ok{args=sourcewriterlist.Cons(snap,l)}else{v,k:=silver.ScopedSourceSiliconDomainSeqVector(sorts);if !k{return nil,false};vector,k=sourcewritervec.PrependOne(v,snap);if !k{return nil,false}}
 out,k:=sourceSymbolConverterToSort(c,f.Typ(),w.sorts);if !k{return nil,false}
 if !sourceSelectedFactoryModule(HeapDepFunObj,w.factories){return nil,false}
 idModule,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};id,k:=sourceIdentifierApply(idModule,f.Name(),w.ids);if !k{return nil,false}
 return sourceHeapDepFunApply(HeapDepFunObj,&sourceFunArgs{id:id,args:args,vector:vector,result:out},w.factories)
}
