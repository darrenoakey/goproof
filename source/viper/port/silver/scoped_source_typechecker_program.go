// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala65–97 actual independent source program checks.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTypeCheckerCheckProgram(x *TypeChecker,p *PProgram)bool{
    if _,known:=sourceTypeCheckerFields(x);!known{return false}
    o,known:=sourcePProgramFields(p);if !known{return false}
    if !sourcewriterlist.Forall(o.domains,func(d *PDomain)bool{return sourceTypeCheckerDomainFunctions(x,d)}){return false}
    if !sourcewriterlist.Forall(o.fields,func(f *PFields)bool{return sourceTypeCheckerFieldsCheck(x,f)}){return false}
    if !sourcewriterlist.Forall(o.functions,func(f *PFunction)bool{return sourceTypeCheckerFunctionDeclaration(x,f)}){return false}
    if !sourcewriterlist.Forall(o.predicates,func(p *PPredicate)bool{return sourceTypeCheckerPredicateDeclaration(x,p)}){return false}
    if !sourcewriterlist.Forall(o.methods,func(m *PMethod)bool{return sourceTypeCheckerMethodDeclaration(x,m)}){return false}
    // Actual extension callback/source Option diagnostic owner not
    // translated; canonical Nil produces no callback.
    if !o.extensions.IsEmpty(){return false}
    if !sourcewriterlist.Forall(o.domains,func(d *PDomain)bool{return sourceTypeCheckerDomainAxioms(x,d)}){return false}
    if !sourcewriterlist.Forall(o.functions,func(f *PFunction)bool{return sourceTypeCheckerFunctionBody(x,f)}){return false}
    if !sourcewriterlist.Forall(o.predicates,func(p *PPredicate)bool{return sourceTypeCheckerPredicateBody(x,p)}){return false}
    return sourcewriterlist.Forall(o.methods,func(m *PMethod)bool{return sourceTypeCheckerMethodBody(x,m)})
}
func sourceTypeCheckerRun(x *TypeChecker,p *PProgram,warn bool)(bool,bool){
    if _,known:=sourceTypeCheckerFields(x);!known{return false,false}
    x.warnAboutFunctionPermAmounts=warn
    if !sourceTypeCheckerCheckProgram(x,p){return false,false}
    return sourceTypeCheckerSuccess(x)
}
