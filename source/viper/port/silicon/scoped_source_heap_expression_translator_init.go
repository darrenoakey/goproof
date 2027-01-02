// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceHeapTranslatorWitness struct{
    self *sourceHeapTranslatorWitness
    class func()bool
    seqModule func()bool
    reporterKnown func(silver.Reporter)bool
}
type sourceHeapTranslatorConstruction struct{self *sourceHeapTranslatorConstruction;w *sourceHeapTranslatorWitness;used bool}
type sourceHeapExpressionTranslatorOwner struct{
    self *HeapAccessReplacingExpressionTranslator;witness *sourceHeapTranslatorWitness
    converter *DefaultSymbolConverterImpl
    fresh func(string,Sort,sourceoption.Option[silver.PType])(*Var,bool)
    resolutionFailureMessage func(silver.Positioned,*FunctionData)(string,bool)
    stopOnResolutionFailure func(silver.Positioned,*FunctionData)(bool,bool)
    reporter silver.Reporter
    encoding *DefaultFunctionEncoding
    logger rt.Lazy[Logger]
    context sourcewriterlist.List[ExpContext]
    functionData scala21318treeseqmap.SourceValueTreeSeqMap
    assigned bool
    program *silver.Program
    function *silver.Function
    data *FunctionData
    bodyTranslated,postTranslated bool
}
func(w *sourceHeapTranslatorWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.seqModule!=nil&&w.reporterKnown!=nil}
func sourceHeapTranslatorClass(w *sourceHeapTranslatorWitness)(*sourceHeapTranslatorConstruction,bool){
    if !w.known()||!w.class(){return nil,false};c:=&sourceHeapTranslatorConstruction{w:w};c.self=c;return c,true
}
func sourceHeapTranslatorConstruct(c *sourceHeapTranslatorConstruction,converter *DefaultSymbolConverterImpl,fresh func(string,Sort,sourceoption.Option[silver.PType])(*Var,bool),failure func(silver.Positioned,*FunctionData)(string,bool),stop func(silver.Positioned,*FunctionData)(bool,bool),reporter silver.Reporter,encoding *DefaultFunctionEncoding)(*HeapAccessReplacingExpressionTranslator,bool){
    if c==nil||c.self!=c||c.used||!c.w.known()||converter==nil||fresh==nil||failure==nil||stop==nil||!c.w.reporterKnown(reporter)||!sourceDefaultFunctionEncodingKnown(encoding){return nil,false};c.used=true
    x:=&HeapAccessReplacingExpressionTranslator{symbolConverter:converter,reporter:reporter,functionEncoding:encoding}
    o:=&sourceHeapExpressionTranslatorOwner{self:x,witness:c.w,converter:converter,fresh:fresh,resolutionFailureMessage:failure,stopOnResolutionFailure:stop,reporter:reporter,encoding:encoding}
    // Original ExpressionTranslator inherited isBuiltin false, then
    // LazyLogging lazy logger untouched. Concrete eager fields in order:
    // program/func/data null, ignoreAccessPredicates false, failed false,
    // Seq.empty actual receiver/List, checkInnerContexts false, map null.
    x.ExpressionTranslatorBase.InitSelf(x);x.ExpressionTranslatorBase.isBuiltin=false
    x.program=nil;x.func_=nil;x.data=nil;x.ignoreAccessPredicates=false;x.failed=false
    if !c.w.seqModule(){return nil,false};o.context=sourcewriterlist.Nil[ExpContext]()
    x.checkInnerContexts=false
    x.ExpressionTranslatorBase.sourceHeapTranslator=x;x.sourceHeapTranslator=o
    return x,sourceHeapTranslatorKnown(x)
}
func sourceHeapTranslatorKnown(x *HeapAccessReplacingExpressionTranslator)bool{
    if x==nil||x.Self()!=x||x.sourceHeapTranslator==nil||x.ExpressionTranslatorBase.sourceHeapTranslator!=x{return false};o:=x.sourceHeapTranslator
    return o.self==x&&o.witness.known()&&o.converter==x.symbolConverter&&o.fresh!=nil&&o.resolutionFailureMessage!=nil&&o.stopOnResolutionFailure!=nil&&o.reporter==x.reporter&&o.witness.reporterKnown(o.reporter)&&o.encoding==x.functionEncoding&&sourceDefaultFunctionEncodingKnown(o.encoding)&&x.logger==nil&&x.program==o.program&&x.func_==o.function&&x.data==o.data&&(!o.bodyTranslated&&!o.postTranslated&&o.program==nil&&o.function==nil&&o.data==nil||
     o.bodyTranslated&&!o.postTranslated&&o.data!=nil&&sourceFunctionDataPhaseTwoKnown(o.data)&&o.data.program==o.program&&o.data.programFunction==o.function&&o.data.expressionTranslatorField==x||
     o.postTranslated&&!o.bodyTranslated&&o.data!=nil&&(sourceFunctionDataPhaseOneKnown(o.data)||sourceFunctionDataPhaseTwoKnown(o.data))&&o.data.program==o.program&&o.data.expressionTranslatorField==x)&&!x.ignoreAccessPredicates&&!x.failed&&!x.checkInnerContexts&&!x.isBuiltin&&o.context.Known()&&o.context.IsEmpty()&&o.assigned==o.functionData.Known()
}
func sourceHeapTranslatorSetFunctionData(x *HeapAccessReplacingExpressionTranslator,m scala21318treeseqmap.SourceValueTreeSeqMap)bool{
    if !sourceHeapTranslatorKnown(x)||!m.Known(){return false};o:=x.sourceHeapTranslator
    // Original delayed assignment is same actual Map owner, not copy.
    o.functionData=m;o.assigned=true
    return sourceHeapTranslatorKnown(x)
}
func(x *HeapAccessReplacingExpressionTranslator)requireOrdinarySourceTranslator(){if x.sourceHeapTranslator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapAccessReplacingExpressionTranslator native entry held"})}}
func(b *ExpressionTranslatorBase)requireOrdinarySourceHeapTranslator(){if b.sourceHeapTranslator!=nil||b.sourceDomainsTranslator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ExpressionTranslator native inherited entry held"})}}
