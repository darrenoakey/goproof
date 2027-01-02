// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionsSupporterWitness struct{
    self *sourceFunctionsSupporterWitness
    verifier Verifier
    module func(Verifier)(first,known bool)
    mapModule,vectorModule,seqModule,seqVarargs,encodingClass func()bool
    config func()(*Config,bool)
    mask func(*Config)(*scallop.SourceScallopOption[bool],bool)
    predef *sourcePredefWitness
    translator *sourceHeapTranslatorWitness
    converter func(Verifier)(*DefaultSymbolConverterImpl,bool)
    reporter func(Verifier)(silver.Reporter,bool)
    decider func(Verifier)(Decider,bool)
    fresh func(Decider,string,Sort,sourceoption.Option[silver.PType])(*Var,bool)
    positionedString func(silver.Positioned)(string,bool)
    positionString func(silver.Position)(string,bool)
    retained *DefaultFunctionsSupporterT
}
type sourceFunctionsSupporterAxiomPair struct{term Term;info *DependencyAnalysisAxiomInfo}
type sourceFunctionsSupporterOwner struct{
    self *DefaultFunctionsSupporterT;base *FunctionsSupporterBase;witness *sourceFunctionsSupporterWitness
    functionData,predicateData scala21318treeseqmap.SourceValueTreeSeqMap
    predicateAssigned bool
    emitted,post sourcewritervec.SourceWriterEffectVector[*sourceFunctionsSupporterAxiomPair]
    freshVars sourcewritervec.SourceWriterEffectVector[*Var]
    encoding *DefaultFunctionEncoding
    translator *HeapAccessReplacingExpressionTranslator
    sortsAfterAnalysis,sortsAfterVerification sourcewriterlist.List[Sort]
    axiomsAfterAnalysis sourcewriterlist.List[Term]
    symbolsAfterVerification sourcewriterlist.List[Decl]
    axiomsAfterVerification sourcewritervec.SourceWriterEffectVector[Term]
}
func(w *sourceFunctionsSupporterWitness)known(v Verifier)bool{
    return w!=nil&&w.self==w&&v!=nil&&w.verifier==v&&w.module!=nil&&w.mapModule!=nil&&w.vectorModule!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil&&w.encodingClass!=nil&&w.config!=nil&&w.mask!=nil&&w.predef.known()&&w.translator.known()&&w.converter!=nil&&w.reporter!=nil&&w.decider!=nil&&w.fresh!=nil&&w.positionedString!=nil&&w.positionString!=nil
}
func sourceFunctionsSupporterKnown(x *DefaultFunctionsSupporterT)bool{
    if x==nil||x.Self()!=x||x.sourceFunctionsSupporter==nil{return false};o:=x.sourceFunctionsSupporter
    return o.self==x&&o.base==&x.FunctionsSupporterBase&&o.witness.known(x.verifier)&&o.witness.retained==x&&o.functionData.Known()&&o.predicateAssigned==o.predicateData.Known()&&o.emitted.Known()&&o.post.Known()&&o.freshVars.Known()&&sourceDefaultFunctionEncodingKnown(o.encoding)&&sourceHeapTranslatorKnown(o.translator)&&o.encoding.sourceDefaultEncoding.supporter==o.witness&&o.encoding==x.functionEncodingField&&o.translator==x.expressionTranslator&&o.sortsAfterAnalysis.Known()&&o.sortsAfterAnalysis.IsEmpty()&&o.sortsAfterVerification.Known()&&o.sortsAfterVerification.IsEmpty()&&o.axiomsAfterAnalysis.Known()&&o.axiomsAfterAnalysis.IsEmpty()&&o.symbolsAfterVerification.Known()&&o.symbolsAfterVerification.IsEmpty()&&o.axiomsAfterVerification.Known()&&o.axiomsAfterVerification.Len()==0
}
func sourceFunctionsSupporterFresh(o *sourceFunctionsSupporterOwner,id string,s Sort,p sourceoption.Option[silver.PType])(*Var,bool){
    w:=o.witness
    d,k:=w.decider(o.base.verifier);if !k||d==nil{return nil,false}
    x,k:=w.fresh(d,id,s,p);if !k||!sourceVarKnown(x){return nil,false}
    o.freshVars,k=sourcewritervec.AppendOne(o.freshVars,x);if !k{return nil,false};return x,true
}
func sourceFunctionsSupporterResolutionMessage(o *sourceFunctionsSupporterOwner,exp silver.Positioned,data *FunctionData)(string,bool){
    // Original interpolation independently demands exp, exp.pos and
    // data.programFunction.name; deferred until failure message is needed.
    if !sourceFunctionDataInitialKnown(data){return "",false}
    // Original StringContext.s arguments (including exp.pos) are evaluated
    // before the formatter performs exp then retained position conversion.
    actualPos:=exp.Pos()
    s,k:=o.witness.positionedString(exp);if !k{return "",false}
    pos,k:=o.witness.positionString(actualPos);if !k{return "",false}
    name:=data.programFunction.Name()
    return "Could not resolve expression "+s+" ("+pos+") during the axiomatisation of function "+name+". This typically happens if the expression is on an infeasible path, i.e. is dead code. The unresolved expression will be replaced by a fresh symbol, i.e. an arbitrary value.",true
}
func sourceFunctionsSupporterModule(v Verifier,w *sourceFunctionsSupporterWitness)(*DefaultFunctionsSupporterT,bool){
    if !w.known(v){return nil,false}
    first,k:=w.module(v);if !k{return nil,false}
    if !first{return w.retained,sourceFunctionsSupporterKnown(w.retained)}
    if w.retained!=nil{return nil,false}
    x:=&DefaultFunctionsSupporterT{};b:=&x.FunctionsSupporterBase;b.InitSelf(x);b.verifier=v
    o:=&sourceFunctionsSupporterOwner{self:x,base:b,witness:w}
    // Original class fields in order: program null, Map.empty,
    // three independent Vector.empty demands.
    b.program=nil
    if !w.mapModule(){return nil,false};o.functionData=scala21318treeseqmap.EmptySourceValueTreeSeqMap()
    if !w.vectorModule(){return nil,false};o.emitted=sourcewritervec.EmptySourceVector[*sourceFunctionsSupporterAxiomPair]()
    if !w.vectorModule(){return nil,false};o.freshVars=sourcewritervec.EmptySourceVector[*Var]()
    if !w.vectorModule(){return nil,false};o.post=sourcewritervec.EmptySourceVector[*sourceFunctionsSupporterAxiomPair]()
    // Original dynamic mask option, selected false creates actual DefaultFunctionEncoding.
    cfg,k:=w.config();if !k||cfg==nil{return nil,false};opt,k:=w.mask(cfg);if !k||opt==nil{return nil,false};mask,k:=opt.ToOption();if !k||mask.IsEmpty()||mask.Get()||!w.encodingClass(){return nil,false}
    o.encoding,k=sourceNewDefaultFunctionEncoding(w.predef,w);if !k{return nil,false};b.functionEncodingField=o.encoding
    // Original translator new-expression class before independent converter,
    // fresh/resolution/false closures, reporter and encoding argument.
    ctor,k:=sourceHeapTranslatorClass(w.translator);if !k{return nil,false}
    converter,k:=w.converter(v);if !k{return nil,false}
    fresh:=func(id string,s Sort,p sourceoption.Option[silver.PType])(*Var,bool){return sourceFunctionsSupporterFresh(o,id,s,p)}
    failure:=func(e silver.Positioned,d *FunctionData)(string,bool){return sourceFunctionsSupporterResolutionMessage(o,e,d)}
    stop:=func(silver.Positioned,*FunctionData)(bool,bool){return false,true}
    reporter,k:=w.reporter(v);if !k{return nil,false}
    o.translator,k=sourceHeapTranslatorConstruct(ctor,converter,fresh,failure,stop,reporter,o.encoding);if !k{return nil,false};b.expressionTranslator=o.translator
    // predicateData original null; three independent Seq.empty values.
    if !w.seqModule(){return nil,false};o.sortsAfterAnalysis=sourcewriterlist.Nil[Sort]()
    if !w.seqModule(){return nil,false};o.axiomsAfterAnalysis=sourcewriterlist.Nil[Term]()
    if !w.seqModule(){return nil,false};o.sortsAfterVerification=sourcewriterlist.Nil[Sort]()
    // Original functionData empty values.flatMap/partition then comment,
    // ordered Left/Right concatenation and collect (same reviewed lower).
    o.symbolsAfterVerification,k=sourcePredicateSupporterInitialSymbols(o.functionData);if !k{return nil,false}
    // Original emittedFunctionAxiomsWithInfo.map _._1, actual Vector.
    o.axiomsAfterVerification,k=sourcewritervec.Map(o.emitted,func(p *sourceFunctionsSupporterAxiomPair)(Term,bool){return p.term,true});if !k{return nil,false}
    b.sourceFunctionsSupporter=o;w.retained=x
    return x,sourceFunctionsSupporterKnown(x)
}
func(b *FunctionsSupporterBase)requireOrdinarySourceFunctionsSupporter(){if b.sourceFunctionsSupporter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionsSupporter native entry held"})}}
