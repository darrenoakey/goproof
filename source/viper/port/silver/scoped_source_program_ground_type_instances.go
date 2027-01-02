// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original Program.scala274 same lazy groundTypeInstances.
package silver
import "gobra-direct/viper/deps/scalachamp"
type sourceProgramGroundTypeWitness struct{
    self *sourceProgramGroundTypeWitness
    module func()(*DomainInstancesT,bool)
    defaultThreshold func(*DomainInstancesT)(int32,bool)
    defaultType func()(Type,bool)
    ctor *sourceDomainCoordinateWitness
}
func(w *sourceProgramGroundTypeWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.defaultThreshold!=nil&&w.defaultType!=nil&&w.ctor.known()}
type sourceProgramGroundTypeResult struct{
    self *sourceProgramGroundTypeResult
    program *Program
    witness *sourceProgramGroundTypeWitness
    value scalachamp.Set[Type]
}
func sourceProgramGroundTypeInstances(p *Program,w *sourceProgramGroundTypeWitness)(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if _,k:=ScopedSourceProgramFieldsOf(p);!k||!w.known(){return no,false}
    result,k:=p.groundTypeInstances.GetQualified(func()(any,bool){
        // Original lazy body actual stable DomainInstances receiver,
        // then default accessor on the same captured q receiver (Scala
        // default-argument transformation), then actual source method.
        m,k:=w.module();if !k||m==nil||m!=DomainInstances{return nil,false}
        threshold,k:=w.defaultThreshold(m);if !k||threshold!=1{return nil,false}
        value,k:=sourceDomainFindNecessaryTypeInstances(p,threshold,w.defaultType,w.ctor);if !k{return nil,false}
        owner:=&sourceProgramGroundTypeResult{program:p,witness:w,value:value};owner.self=owner
        return owner,true
    },func(cached any)bool{
        r,k:=cached.(*sourceProgramGroundTypeResult);return k&&r!=nil&&r.self==r&&r.program==p&&r.witness==w&&r.value.Valid()
    });if !k{return no,false}
    r,yes:=result.(*sourceProgramGroundTypeResult);if !yes||r==nil||r.self!=r||r.program!=p||r.witness!=w||!r.value.Valid(){return no,false}
    return r.value,true
}
