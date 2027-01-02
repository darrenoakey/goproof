// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultDomainsContributor.analyze necessary domain types,
// name map and actual Domain.instantiate.
package silicon
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/scala21318treeseqmap"
    "gobra-direct/viper/silver"
)
type sourceUserDomainPrepareEffects struct{
    self *sourceUserDomainPrepareEffects
    ground *silver.ScopedSourceGroundTypeAccess
    packageModule,mapModule func()bool
    domainName func(*silver.Domain,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
    typeName func(*silver.DomainType,string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
}
func(w *sourceUserDomainPrepareEffects)known()bool{return w!=nil&&w.self==w&&w.ground.Known()&&w.packageModule!=nil&&w.mapModule!=nil&&w.domainName!=nil&&w.typeName!=nil}
type sourceUserDomainPrepared struct{
    self *sourceUserDomainPrepared
    program *silver.Program
    effects *sourceUserDomainPrepareEffects
    types scalachamp.Set[*silver.DomainType]
    domains scalachamp.Set[*silver.Domain]
}
func sourceUserDomainAnalyzePrepare(p *silver.Program,w *sourceUserDomainPrepareEffects)(*sourceUserDomainPrepared,bool){
    if !w.known(){return nil,false}
    src,k:=w.ground.GroundTypeInstances(p);if !k{return nil,false}
    typeOps,k:=scalachamp.NewOps(func(d *silver.DomainType)(uint32,bool){if !silver.ScopedSourceBuiltinTypeKnown(d){return 0,false};return silver.SourceTypeHash(d)},func(a,b *silver.DomainType)(bool,bool){if !silver.ScopedSourceBuiltinTypeKnown(a)||!silver.ScopedSourceBuiltinTypeKnown(b){return false,false};return silver.SourceTypeEqual(a,b)},func(a,b *silver.DomainType)(bool,bool){return a==b,silver.ScopedSourceBuiltinTypeKnown(a)&&silver.ScopedSourceBuiltinTypeKnown(b)});if !k{return nil,false}
    necessary,k:=scalachamp.SourceSetCollectActual(src,typeOps,func(t silver.Type)(*silver.DomainType,bool,bool){
        if !silver.ScopedSourceBuiltinTypeKnown(t){return nil,false,false}
        d,k:=t.(*silver.DomainType);return d,k,true
    });if !k{return nil,false}
    // Original package.toMap receiver before Program.domains strict map.
    if !w.packageModule(){return nil,false}
    fields,k:=silver.ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
    pairs,k:=sourcewriterlist.MapQualified(fields.Domains,func(d *silver.Domain)(*scala21318treeseqmap.SourceValueTreeSeqPair,bool){
        if !silver.ScopedSourceBuiltinDomainKnown(d){return nil,false}
        name:=d.Name();key,k:=w.domainName(d,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
        return scala21318treeseqmap.NewSourceValueTreeSeqPair(key,d)
    });if !k||!w.mapModule(){return nil,false}
    nameMap,k:=scala21318treeseqmap.EmptySourceValueTreeSeqMap().ConcatPairs(pairs,func(a,b any)(bool,bool){
        x,xk:=a.(*silver.Domain);y,yk:=b.(*silver.Domain);if !xk||!yk{return false,false};return silver.ScopedSourceBuiltinDomainEqual(x,y)
    });if !k{return nil,false}
    // Original instantiatedDomains = necessaryDomainTypes.map complete
    // actual receiver-family factory, domainNameMap then instantiate.
    domainOps,k:=scalachamp.NewOps(silver.ScopedSourceBuiltinDomainHash,silver.ScopedSourceBuiltinDomainEqual,func(a,b *silver.Domain)(bool,bool){return a==b,silver.ScopedSourceBuiltinDomainKnown(a)&&silver.ScopedSourceBuiltinDomainKnown(b)});if !k{return nil,false}
    domains,k:=scalachamp.SourceSetMapActual(necessary,domainOps,func(d *silver.DomainType)(*silver.Domain,bool){
        name:=d.DomainName();key,k:=w.typeName(d,name);if !k||!scala21318treeseqmap.SourceTreeSeqKeyMatches(key,name){return nil,false}
        raw,k:=nameMap.Apply(key);if !k{return nil,false};domain,k:=raw.(*silver.Domain);if !k{return nil,false}
        return w.ground.InstantiateDomain(domain,d,p)
    });if !k{return nil,false}
    result:=&sourceUserDomainPrepared{program:p,effects:w,types:necessary,domains:domains};result.self=result;return result,true
}
