// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual TerminationEncoding.scala102–177 original eager DomainType,
// DomainFunc and Domain construction order, selected List/Map sources.
package typeless
import(
 in "gobra-direct/ast/ast_internal"
 "gobra-direct/viper/deps/sourcewriterlist"
 vpr "gobra-direct/viper/silver"
)
func sourceTerminationDomainApp(f *vpr.DomainFunc,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)*vpr.DomainFuncApp{
 args:=sourcewriterlist.Nil[vpr.Exp]()
 types:=vpr.ScopedSourceEmptyDomainMapN()
 result,known:=vpr.ScopedSourceDomainAppMapNApply(f,vpr.SourceDomainSeqList(args),types,pos,info,errT)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source TerminationDomain app"})};return result
}
func sourceTerminationFunction(name,domain string)*vpr.DomainFunc{
 args:=sourcewriterlist.Nil[*vpr.LocalVarDecl]()
 typ,known:=vpr.NewScopedSourceEmptyDomainType(domain,vpr.ScopedSourceDomainEmptyTypeMap(),sourcewriterlist.Nil[*vpr.TypeVar]())
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source TerminationDomain type"})}
 f,known:=vpr.NewScopedSourceDomainFuncList(name,args,typ,false,vpr.NoPosition,vpr.NoInfo,domain,vpr.NoTrafos)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source TerminationDomain function"})};return f
}
func(e *TerminationEncoding)sourceTerminationAxiom(name string,args sourcewriterlist.List[vpr.Exp])vpr.DomainAxiom{
 key:=vpr.NewTypeVar("T")
 typ,known:=vpr.NewScopedSourceEmptyDomainTypeOf(e.termDomain,vpr.ScopedSourceDomainEmptyTypeMap())
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source termination axiom type"})}
 types,known:=vpr.NewScopedSourceDomainTypeMap1(key,typ)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source termination axiom type map"})}
 app,known:=vpr.ScopedSourceDirectDomainAppList1(name,args,types,vpr.NoPosition,vpr.NoInfo,vpr.Bool,e.wfOrderDomainName,vpr.NoTrafos)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source termination axiom app"})}
 return vpr.NewAnonymousDomainAxiom(app,vpr.NoPosition,vpr.NoInfo,e.termDomainWFOrderName,vpr.NoTrafos)
}
func(e *TerminationEncoding)sourceTerminationDomains(){
 e.itfMethod=sourceTerminationFunction("ItfMethodMeasure",e.domainName)
 e.nonItfMethod=sourceTerminationFunction("NonItfMethodMeasure",e.domainName)
 domain,known:=vpr.NewScopedSourceListDomain(e.domainName,vpr.ScopedSourceListDomainFields{Functions:sourcewriterlist.Literal(e.itfMethod,e.nonItfMethod),Axioms:sourcewriterlist.Nil[vpr.DomainAxiom](),TypVars:sourcewriterlist.Nil[*vpr.TypeVar]()},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual TerminationDomain"})};e.termDomain=domain
 e.wfOrderDomainName="WellFoundedOrder"
 e.termDomainWFOrderName=e.domainName+"WellFoundedOrder"
 funcs:=sourcewriterlist.Nil[*vpr.DomainFunc]()
 axioms:=sourcewriterlist.Literal[vpr.DomainAxiom](
   e.sourceTerminationAxiom("decreasing",sourcewriterlist.Literal[vpr.Exp](e.nonItfMethodApp(vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos),e.itfMethodApp(vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos))),
   e.sourceTerminationAxiom("bounded",sourcewriterlist.Literal[vpr.Exp](e.nonItfMethodApp(vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos))),
   e.sourceTerminationAxiom("bounded",sourcewriterlist.Literal[vpr.Exp](e.itfMethodApp(vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos))),
 )
 order,known:=vpr.NewScopedSourceListDomain(e.termDomainWFOrderName,vpr.ScopedSourceListDomainFields{Functions:funcs,Axioms:axioms,TypVars:sourcewriterlist.Nil[*vpr.TypeVar]()},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
 if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual TerminationDomainWellFoundedOrder"})};e.termDomainWFOrder=order
}
