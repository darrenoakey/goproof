// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Narrow actual source cross-package authority boundary. Original
// Program.groundTypeInstances and DomainInstances.makeTypeCoordinate;
// no inferred module, class or default value witness.
package silver
import "gobra-direct/viper/deps/scalachamp"
type ScopedSourceGroundTypeAccessEffects struct{
    DomainInstancesModule func()(*DomainInstancesT,bool)
    DefaultThreshold func(*DomainInstancesT)(int32,bool)
    DefaultType func()(Type,bool)
    CoordinateClass,CoordinateCompanion func(string)bool
    SeqModule func()bool
    CollectionClassModule func()(first,known bool)
    EnumerationClass,EnumerationValClass func()bool
}
type ScopedSourceGroundTypeAccess struct{
    self *ScopedSourceGroundTypeAccess
    witness *sourceProgramGroundTypeWitness
}
func NewScopedSourceGroundTypeAccess(e ScopedSourceGroundTypeAccessEffects)(*ScopedSourceGroundTypeAccess,bool){
    if e.DomainInstancesModule==nil||e.DefaultThreshold==nil||e.DefaultType==nil||e.CoordinateClass==nil||e.CoordinateCompanion==nil||e.SeqModule==nil||e.CollectionClassModule==nil||e.EnumerationClass==nil||e.EnumerationValClass==nil{return nil,false}
    // Pure technical retained capability; no original effect is
    // demanded until each actual source call site.
    collection:=&sourceCollectionClassWitness{Module:e.CollectionClassModule,EnumerationClass:e.EnumerationClass,ValClass:e.EnumerationValClass};collection.self=collection
    ctor:=&sourceDomainCoordinateWitness{class:e.CoordinateClass,companion:e.CoordinateCompanion,seqModule:e.SeqModule,collection:collection};ctor.self=ctor
    witness:=&sourceProgramGroundTypeWitness{module:e.DomainInstancesModule,defaultThreshold:e.DefaultThreshold,defaultType:e.DefaultType,ctor:ctor};witness.self=witness
    a:=&ScopedSourceGroundTypeAccess{witness:witness};a.self=a;return a,a.Known()
}
func(a *ScopedSourceGroundTypeAccess)Known()bool{return a!=nil&&a.self==a&&a.witness.known()}
func(a *ScopedSourceGroundTypeAccess)GroundTypeInstances(p *Program)(scalachamp.Set[Type],bool){
    if !a.Known(){return scalachamp.Set[Type]{},false}
    return sourceProgramGroundTypeInstances(p,a.witness)
}
func ScopedSourceBuiltinTypeKnown(t Type)bool{return sourceDomainGroundTypeKnown(t)}
func ScopedSourceBuiltinDomainKnown(d *Domain)bool{_,_,k:=scopedSourceDomainFields(d);return k}
func ScopedSourceBuiltinFindDomain(p *Program,name string)(*Domain,bool){return sourceDomainGroundFindDomain(p,name)}
func ScopedSourceBuiltinDomainHash(d *Domain)(uint32,bool){return sourceChopperDomainHash(d)}
func ScopedSourceBuiltinDomainEqual(a,b *Domain)(bool,bool){return sourceTerminationNodeEqual(a,b,make(map[sourceParsedNodePair]bool))}
