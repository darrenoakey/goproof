// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original SymbolConverter.scala57–75 independent source formal type
// map and retained DomainFunc interpretation/Program Option lookup.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourceoption"
)
func ScopedSourceBuiltinDomainFormalTypes(f *DomainFunc)(SourceDomainSeq[Type],bool){
    var no SourceDomainSeq[Type]
    if !scopedSourceDomainFuncKnown(f){return no,false}
    o:=f.sourceDomainFunc
    if o.parsed{
        xs,k:=sourcewriterlist.MapQualified(o.parsedArgs,func(a sourceParsedDomainFuncArg)(Type,bool){t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)})
        if !k{return no,false};return SourceDomainSeqList(xs),true
    }
    if !o.vector{
        xs,k:=sourcewriterlist.MapQualified(o.listArgs,func(a *LocalVarDecl)(Type,bool){t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)})
        if !k{return no,false};return SourceDomainSeqList(xs),true
    }
    if o.arguments.Len()>32{return no,false}
    xs,k:=sourcewritervec.Map(o.arguments,func(a *LocalVarDecl)(Type,bool){t:=a.Typ();return t,sourcePureFunctionNodeOwned(t)})
    if !k{return no,false};return SourceDomainSeqVector(xs),true
}
func ScopedSourceBuiltinDomainInterpretation(f *DomainFunc)(sourceoption.Option[string],bool){
    if !scopedSourceDomainFuncKnown(f){return sourceoption.None[string](),false}
    return f.sourceDomainFunc.interpretation,true
}
func ScopedSourceBuiltinFindDomainFunctionOptionally(p *Program,name string)(sourceoption.Option[*DomainFunc],bool){
    return sourceTerminationDomainFunctionOption(p,name)
}
