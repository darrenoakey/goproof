// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original SymbolConverter.scala54–76 actual selected domain conversion.
package silicon
import(
    "strings"
    "gobra-direct/viper/silver"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
type sourceBuiltinDomainFunctionEffects struct{self *sourceBuiltinDomainFunctionEffects;identifiers *sourceIdentifierModuleWitness;factories *sourceSelectedFactoryWitness}
func(w *sourceBuiltinDomainFunctionEffects)known()bool{return w!=nil&&w.self==w&&w.identifiers.known()&&w.factories.known()}
func sourceBuiltinDomainSortSpecificId(name string,sorts sourcewriterlist.List[Sort],w *sourceBuiltinDomainFunctionEffects)(Identifier,bool){
    if !w.known()||!sorts.Known()||sorts.IsEmpty(){return nil,false}
    id,k:=sourceIdentifierModule(w.identifiers);if !k{return nil,false}
    // Original mkString("[",",","]"): source builder append start
    // then actual positive list iterator and first/remaining elements.
    var b strings.Builder;b.WriteString("[")
    it,k:=sourcewriterlist.NewSourceListIterator(sorts);if !k{return nil,false}
    more,k:=it.HasNext();if !k||!more{return nil,false}
    v,k:=it.Next();if !k{return nil,false};str,k:=sourceSortString(v);if !k{return nil,false};b.WriteString(str)
    for{
        more,k=it.HasNext();if !k{return nil,false};if !more{break};b.WriteString(",")
        v,k=it.Next();if !k{return nil,false};str,k=sourceSortString(v);if !k{return nil,false};b.WriteString(str)
    }
    b.WriteString("]")
    return sourceIdentifierApply(id,name+b.String(),w.identifiers)
}
func sourceDomainFunctionWithSorts(f *silver.DomainFunc,sorts silver.SourceDomainSeq[Sort],program *silver.Program,w *sourceBuiltinDomainFunctionEffects)(*DomainFun,bool){
    if !silver.ScopedSourceBuiltinDomainFuncKnown(f)||!w.known(){return nil,false}
    var args sourcewriterlist.List[Sort];var vector sourcewritervec.SourceWriterEffectVector[Sort];var out Sort;var k bool
    if l,ok:=silver.ScopedSourceSiliconDomainSeqList(sorts);ok{
        if l.IsEmpty(){return nil,false}
        args,k=sourcewriterlist.InitPositive(l);if !k{return nil,false}
        out,k=sourcewriterlist.LastPositive(l);if !k{return nil,false}
    }else{
        v,ok:=silver.ScopedSourceSiliconDomainSeqVector(sorts);if !ok||v.Len()==0{return nil,false}
        vector,k=sourcewritervec.InitPositiveFitting(v);if !k{return nil,false}
        out,k=sourcewritervec.LastPositiveFitting(v);if !k{return nil,false}
    }
    found,k:=silver.ScopedSourceBuiltinFindDomainFunctionOptionally(program,f.Name());if !k{return nil,false}
    var id Identifier
    if found.IsEmpty(){
        module,k:=sourceIdentifierModule(w.identifiers);if !k{return nil,false}
        id,k=sourceIdentifierApply(module,f.Name(),w.identifiers);if !k{return nil,false}
    }else{
        name:=f.Name();outSorts:=sourcewriterlist.Cons(out,sourcewriterlist.Nil[Sort]())
        id,k=sourceBuiltinDomainSortSpecificId(name,outSorts,w);if !k{return nil,false}
    }
    if !sourceSelectedFactoryModule(DomainFunObj,w.factories){return nil,false}
    return sourceDomainFunApply(DomainFunObj,&sourceFunArgs{id:id,args:args,vector:vector,result:out},w.factories)
}
func sourceBuiltinDomainFunction(x *BuiltinDomainAwareSymbolConverter,f *silver.DomainFunc,program *silver.Program,w *sourceBuiltinDomainFunctionEffects)(Applicable,bool){
    if !sourceBuiltinAwareKnown(x){return nil,false}
    return sourceDomainFunctionBody(f,program,w,func(t silver.Type)(Sort,bool){return sourceBuiltinAwareToSort(x,t)})
}
func sourceDefaultDomainFunction(c *DefaultSymbolConverterImpl,f *silver.DomainFunc,program *silver.Program,sortFactory *sourceSymbolSortFactory,w *sourceBuiltinDomainFunctionEffects)(Applicable,bool){
    if !sortFactory.known(c){return nil,false}
    return sourceDomainFunctionBody(f,program,w,func(t silver.Type)(Sort,bool){return sourceSymbolConverterToSort(c,t,sortFactory)})
}
func sourceDomainFunctionBody(f *silver.DomainFunc,program *silver.Program,w *sourceBuiltinDomainFunctionEffects,toSort func(silver.Type)(Sort,bool))(Applicable,bool){
    if !silver.ScopedSourceBuiltinDomainFuncKnown(f)||!w.known()||toSort==nil{return nil,false}
    types,k:=silver.ScopedSourceBuiltinDomainFormalTypes(f);if !k{return nil,false}
    in,k:=silver.ScopedSourceSiliconMapSeq(types,toSort);if !k{return nil,false}
    out,k:=toSort(f.Typ());if !k{return nil,false}
    interpretation,k:=silver.ScopedSourceBuiltinDomainInterpretation(f);if !k{return nil,false}
    l,list:=silver.ScopedSourceSiliconDomainSeqList(in)
    v,vector:=silver.ScopedSourceSiliconDomainSeqVector(in)
    if list==vector{return nil,false}
    if interpretation.IsEmpty(){
        var appended silver.SourceDomainSeq[Sort]
        if list{appended=silver.SourceDomainSeqList(sourcewriterlist.AppendOne(l,out))}else{
            v,k=sourcewritervec.AppendOne(v,out);if !k{return nil,false};appended=silver.SourceDomainSeqVector(v)
        }
        return sourceDomainFunctionWithSorts(f,appended,program,w)
    }
    if !sourceSelectedFactoryModule(SMTFunObj,w.factories){return nil,false}
    module,k:=sourceIdentifierModule(w.identifiers);if !k{return nil,false}
    actual,k:=silver.ScopedSourceBuiltinDomainInterpretation(f);if !k||actual.IsEmpty(){return nil,false}
    id,k:=sourceIdentifierApply(module,actual.Get(),w.identifiers);if !k{return nil,false}
    return sourceSMTFunApply(SMTFunObj,&sourceFunArgs{id:id,args:l,vector:v,result:out},w.factories)
}
