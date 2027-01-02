// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.scala38–43 collectGroundTypes selected map
// families; no raw typVarMap projection as source authority.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDomainGroundAppMap struct{
    zero ScopedSourceDomainTypeMap0
    one ScopedSourceDomainTypeMap1
    many ScopedSourceDomainTypeMapN
}
func sourceDomainGroundAppMapOf(x *DomainFuncApp)(sourceDomainGroundAppMap,bool){
    var no sourceDomainGroundAppMap
    switch{
    case x!=nil&&x.sourceDomainApp!=nil:
        _,m,k:=ScopedSourceDomainAppFields(x);return sourceDomainGroundAppMap{zero:m},k
    case scopedSourceDomainAppList1Marked(x):
        if !scopedSourceDomainAppList1Known(x){return no,false};return sourceDomainGroundAppMap{one:x.sourceDomainAppList1.types},true
    case scopedSourceDomainAppVec1Marked(x):
        if !scopedSourceDomainAppVec1Known(x){return no,false};return sourceDomainGroundAppMap{one:x.sourceDomainAppVec1.types},true
    case scopedSourceDomainAppMapNMarked(x):
        if !scopedSourceDomainAppMapNKnown(x){return no,false};return sourceDomainGroundAppMap{many:x.sourceDomainAppMapN.types},true
    default:return no,false // retained termination ListMap separately held
    }
}
func(m sourceDomainGroundAppMap)values()(scalachamp.Map[*TypeVar,Type],bool){
    if m.zero.known(){return scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory)}
    if m.one.known(){return m.one.owner.value,true}
    if m.many.known(){return m.many.owner.source,true}
    return scalachamp.Map[*TypeVar,Type]{},false
}
func sourceDomainGroundAppConcrete(x *DomainFuncApp)(bool,bool){
    // Original typVarMap.values.forall(_.isConcrete) actual retained
    // map with direct values iterator, no fabricated empty success.
    m,k:=sourceDomainGroundAppMapOf(x);if !k{return false,false}
    lower,k:=m.values();if !k{return false,false}
    it,k:=scalachamp.NewSourceMapValueIterator(lower);if !k{return false,false}
    for{more,k:=it.HasNext();if !k{return false,false};if !more{return true,true};v,k:=it.Next();if !k{return false,false};yes,k:=sourceSelectedTypeConcrete(v);if !k||!yes{return yes,k}}
}
func sourceDomainGroundFindDomain(p *Program,name string)(*Domain,bool){
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
    p.DomainsByName();result:=sourceProgramNameGet(&p.sourceProgram.domainsNames,name);if result.IsEmpty(){return nil,false};return result.Get(),true
}
func sourceDomainGroundAppType(x *DomainFuncApp,p *Program)(*DomainType,bool){
    if !sourcePureFunctionNodeOwned(x){return nil,false}
    // Original DomainType(dfa.domainName,dfa.typVarMap)(
    // p.findDomain(dfa.domainName).typVars) independent repeated name.
    name:=x.DomainName();m,k:=sourceDomainGroundAppMapOf(x);if !k{return nil,false}
    domain,k:=sourceDomainGroundFindDomain(p,x.DomainName());if !k{return nil,false}
    f,_,k:=scopedSourceDomainFields(domain);if !k{return nil,false}
    if m.zero.known(){if !f.TypVars.list.Known(){return nil,false};return NewScopedSourceEmptyDomainType(name,m.zero,f.TypVars.list)}
    if m.one.known(){if !f.TypVars.list.Known(){return nil,false};return sourceDomainTypeNew(name,m.one.owner,f.TypVars.list)}
    if m.many.known(){
        if f.TypVars.list.Known(){return sourceNewListDomainType(name,m.many,f.TypVars.list)}
        return NewScopedSourceVectorDomainType(name,m.many,f.TypVars.vector)
    }
    return nil,false
}
func sourceDomainGroundCollect(n Node,p *Program,ops *scalachamp.Ops[Type])(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if !sourcePureFunctionNodeOwned(n)||ops==nil{return no,false}
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return no,false}
    known:=true
    // Visitor.reduceTree complete original child map before actual
    // PF probe then application, independently repeated guard.
    rule:=&sourceChopperVisitorRule[Type]{
        defined:func(n Node)bool{
            if !known{return false}
            var yes bool
            switch x:=n.(type){case Type:yes,known=sourceSelectedTypeConcrete(x);case *DomainFuncApp:yes,known=sourceDomainGroundAppConcrete(x);default:return false}
            return known&&yes
        },
        apply:func(n Node)(Type,bool){
            switch x:=n.(type){
            case Type:yes,k:=sourceSelectedTypeConcrete(x);return x,k&&yes
            case *DomainFuncApp:yes,k:=sourceDomainGroundAppConcrete(x);if !k||!yes{return nil,false};return sourceDomainGroundAppType(x,p)
            default:return nil,false
            }
        },
    }
    hits,k:=sourceChopperDeepCollect(n,nil,rule);if !k||!known{return no,false}
    // Original independent List.toSet/Set.from knownSize0 or builder
    // and actual List iterator, complete hits before builder creation.
    if hits.IsEmpty(){return scalachamp.Empty(ops,scalachamp.SetFactory)}
    b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
    it,k:=sourcewriterlist.NewSourceListIterator(hits);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};t,k:=it.Next();if !k||!b.Add(t){return no,false}}
    return b.Result(),true
}
