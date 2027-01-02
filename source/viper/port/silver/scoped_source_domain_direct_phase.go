// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.findNecessaryTypeInstances115–136
// unpublished direct-ground-type prefix; later gtis/coordinate phase held.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDomainGroundDirectPhase struct{
    self *sourceDomainGroundDirectPhase
    program *Program
    axiomMap scalachamp.Map[string,sourcewriterlist.List[*sourceDomainFunctionAxiomPair]]
    typeOps *scalachamp.Ops[Type]
    seenGroundTypes *scalachamp.SourceDistinctSet[Type]
    seenGroundDFAs *scalachamp.SourceDistinctSet[*sourceDomainGroundAppKey]
    allGroundDFAs *sourceResolverBuffer[*DomainFuncApp]
    directGroundTypes *scalachamp.Builder[Type]
}
func sourceDomainGroundFunctionRef(x *DomainFuncApp)func(*Program)(*DomainFunc,bool){
    // Original def func: Program=>DomainFunc captures actual receiver,
    // funcname getter is deferred until application.
    return func(p *Program)(*DomainFunc,bool){
        if !sourcePureFunctionNodeOwned(x){return nil,false};name:=x.Funcname()
        p.DomainFunctionsByName();selected:=sourceProgramNameGet(&p.sourceProgram.domainFunctionsNames,name);if selected.IsEmpty(){return nil,false}
        d:=selected.Get();return d,scopedSourceDomainFuncKnown(d)
    }
}
func sourceDomainGroundCompanionType(d *Domain,m sourceDomainGroundAppMap)(*DomainType,bool){
    if d==nil{return nil,false}
    // Actual DomainType.apply(domain,partial) body: domain.name then
    // retained partial map followed by actual domain.typVars.
    name:=d.Name();fields,_,k:=scopedSourceDomainFields(d);if !k{return nil,false}
    if m.zero.known(){if !fields.TypVars.list.Known(){return nil,false};return NewScopedSourceEmptyDomainType(name,m.zero,fields.TypVars.list)}
    if m.one.known(){if !fields.TypVars.list.Known(){return nil,false};return sourceDomainTypeNew(name,m.one.owner,fields.TypVars.list)}
    if m.many.known(){if fields.TypVars.list.Known(){return sourceNewListDomainType(name,m.many,fields.TypVars.list)};return NewScopedSourceVectorDomainType(name,m.many,fields.TypVars.vector)}
    return nil,false
}
func sourceDomainDirectProbe(n Node)(bool,bool){
    switch x:=n.(type){case Type:return sourceSelectedTypeConcrete(x);case *DomainFuncApp:return sourceDomainGroundAppConcrete(x);default:return false,true}
}
func sourceDomainDirectVisit(o *sourceDomainGroundDirectPhase,n Node)bool{
    matched,k:=sourceDomainDirectProbe(n);if !k{return false};if !matched{return true}
    // Original Visitor.visit isDefinedAt then application, with each
    // actual partial function guard independently repeated.
    switch x:=n.(type){
    case Type:
        yes,k:=sourceSelectedTypeConcrete(x);if !k||!yes{return false}
        fresh,k:=o.seenGroundTypes.Add(x);if !k{return false};if !fresh{return true}
        closure,k:=sourceDomainDownClosureGround(x,o.typeOps);return k&&o.directGroundTypes.AddSetIterator(closure)
    case *DomainFuncApp:
        yes,k:=sourceDomainGroundAppConcrete(x);if !k||!yes{return false}
        key,k:=sourceDomainGroundAppMakeKey(x);if !k{return false}
        fresh,k:=o.seenGroundDFAs.Add(key);if !k{return false};if !fresh{return true}
        if !o.allGroundDFAs.addOne(x){return false}
        // Actual p.findDomain(dfa.func(p).domainName), fresh closure
        // before independent original domain name getter.
        fn:=sourceDomainGroundFunctionRef(x);df,k:=fn(o.program);if !k{return false}
        d,k:=sourceDomainGroundFindDomain(o.program,df.DomainName());if !k{return false}
        // Original DomainType(d,dfa.typVarMap), independent map demand.
        partial,k:=sourceDomainGroundAppMapOf(x);if !k{return false}
        t,k:=sourceDomainGroundCompanionType(d,partial);if !k{return false}
        closure,k:=sourceDomainDownClosureGround(t,o.typeOps);return k&&o.directGroundTypes.AddSetIterator(closure)
    default:return false
    }
}
func sourceDomainGroundDirectStart(p *Program)(*sourceDomainGroundDirectPhase,bool){
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
    grouped,k:=sourceDomainFunctionAxiomMap(p);if !k{return nil,false}
    // Original allocation order after full grouped map: two mutable
    // HashSet.empty, ArrayBuffer.empty, immutable Set.newBuilder.
    typeOps,k:=sourceDomainGroundTypeOps();if !k{return nil,false}
    seenTypes,k:=scalachamp.NewSourceDistinctSet(typeOps);if !k{return nil,false}
    appOps,k:=sourceDomainGroundAppKeyOps();if !k{return nil,false}
    seenApps,k:=scalachamp.NewSourceDistinctSet(appOps);if !k{return nil,false}
    apps:=sourceResolverEmptyBuffer[*DomainFuncApp]()
    direct,k:=scalachamp.NewBuilder(typeOps,scalachamp.SetFactory);if !k{return nil,false}
    o:=&sourceDomainGroundDirectPhase{program:p,axiomMap:grouped,typeOps:typeOps,seenGroundTypes:seenTypes,seenGroundDFAs:seenApps,allGroundDFAs:apps,directGroundTypes:direct};o.self=o
    if !sourceProgramPreorder(p,func(n Node)bool{return sourceDomainDirectVisit(o,n)},make(map[Node]bool)){return nil,false}
    // No builder result demand here: original first gtis phase later.
    return o,true
}
