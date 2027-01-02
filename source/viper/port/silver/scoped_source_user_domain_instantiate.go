// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Program.scala564–571 actual Domain.instantiate.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption")
func(a *ScopedSourceGroundTypeAccess)InstantiateDomain(domain *Domain,d *DomainType,program *Program)(*Domain,bool){
    if !a.Known()||!sourceDomainGroundTypeKnown(d){return nil,false}
    fields,_,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    // Original assertion name comparison before actual typeParameters
    // and typVars structural Seq equality, including mixed family.
    same,k:=SourceCauseStringEqual(d.DomainName(),domain.Name());if !k||!same{return nil,false}
    params,k:=sourceDomainCoordinateTypeParams(d);if !k{return nil,false}
    same,k=sourceTerminationMixedSeqEqual(params,fields.TypVars,func(a,b *TypeVar)(bool,bool){return SourceTypeEqual(a,b)});if !k||!same{return nil,false}
    // Actual independent original getInstanceMembers includes ground
    // filtering and each original Program.groundTypeInstances demand.
    pair,k:=sourceDomainInstanceMembers(program,d,a.witness);if !k{return nil,false}
    name:=domain.Name();nilParams:=sourcewriterlist.Nil[*TypeVar]()
    // Original Domain(...) omits interpretation, metadata errT default.
    // No original typVars or interpretation or errT carried into result.
    interpretation:=sourceoption.None[*sourceInterpretationMap]()
    pos,info:=domain.Pos(),domain.Info()
    if pair.functions.list.Known()&&pair.axioms.list.Known(){
        return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:pair.functions.list,Axioms:pair.axioms.list,TypVars:nilParams},interpretation,pos,info,NoTrafos)
    }
    if pair.functions.vector.Known()&&pair.axioms.vector.Known(){return NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:pair.functions.vector,Axioms:pair.axioms.vector},pos,info,NoTrafos)}
    return NewScopedSourceMixedDomain(name,ScopedSourceMixedDomainFields{Functions:pair.functions,Axioms:pair.axioms,TypVars:SourceDomainSeqList(nilParams)},pos,info,NoTrafos)
}
func ScopedSourceUserDomainUniqueFields(f *DomainFunc)(bool,bool,bool){
    if !scopedSourceDomainFuncKnown(f){return false,false,false}
    // Original unique separate from formalArgs.isEmpty; absence of
    // uniqueness makes formalArgs demand unnecessary.
    u:=f.Unique();if !u{return false,false,true}
    o:=f.sourceDomainFunc
    if o.parsed{return true,o.parsedArgs.IsEmpty(),true}
    if o.vector{return true,o.arguments.Len()==0,true}
    return true,o.listArgs.IsEmpty(),true
}
