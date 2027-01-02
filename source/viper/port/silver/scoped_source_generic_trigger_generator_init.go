// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silver
import "reflect"
type ScopedSourceGenericTriggerInitWitness struct{
    TriggerSetModule func()(any,bool)
    EmptyPF func()(any,bool)
    AtomicClass func()bool
    AtomicZero func()(any,bool)
    knownOpaque func(any)bool
    sameOpaque func(any,any)(bool,bool)
}
// Explicit witness constructor prevents representation identity being inferred
// from arbitrary comparable values.
func NewScopedSourceGenericTriggerInitWitness(triggerSet,empty func()(any,bool),atomicClass func()bool,atomicZero func()(any,bool),known func(any)bool,same func(any,any)(bool,bool))*ScopedSourceGenericTriggerInitWitness{
    return &ScopedSourceGenericTriggerInitWitness{triggerSet,empty,atomicClass,atomicZero,known,same}
}
type sourceGenericTriggerInitial[N,Typ,E,V,Q any] struct{
    base *GenericTriggerGeneratorBase[N,Typ,E,V,Q]
    self any
    witness *ScopedSourceGenericTriggerInitWitness
    triggerSet,possible,forbidden,nextUnique any
}
func sourceGenericTriggerSelfSame(a,b any)bool{v,w:=reflect.ValueOf(a),reflect.ValueOf(b);return v.IsValid()&&w.IsValid()&&v.Kind()==reflect.Pointer&&w.Kind()==reflect.Pointer&&!v.IsNil()&&!w.IsNil()&&v.Type()==w.Type()&&v.Pointer()==w.Pointer()}
func(w *ScopedSourceGenericTriggerInitWitness)known()bool{return w!=nil&&w.TriggerSetModule!=nil&&w.EmptyPF!=nil&&w.AtomicClass!=nil&&w.AtomicZero!=nil&&w.knownOpaque!=nil&&w.sameOpaque!=nil}
func ScopedSourceInitGenericTriggerGenerator[N,Typ,E,V,Q any](b *GenericTriggerGeneratorBase[N,Typ,E,V,Q],self any,w *ScopedSourceGenericTriggerInitWitness)bool{
    if b==nil||b.sourceInitial!=nil||b.sourceNativeInitialized||!w.known()||!sourceGenericTriggerSelfSame(b.Self(),self){return false}
    // Actual GenericTriggerGenerator's eager TriggerSet companion, then
    // independent PartialFunction.empty singleton occurrences and new
    // AtomicInteger(0), no invented functional/native state.
    t,k:=w.TriggerSetModule();if !k||!w.knownOpaque(t){return false}
    p,k:=w.EmptyPF();if !k||!w.knownOpaque(p){return false}
    f,k:=w.EmptyPF();if !k||!w.knownOpaque(f){return false}
    same,k:=w.sameOpaque(p,f);if !k||!same{return false}
    if !w.AtomicClass(){return false};a,k:=w.AtomicZero();if !k||!w.knownOpaque(a){return false}
    b.sourceInitial=&sourceGenericTriggerInitial[N,Typ,E,V,Q]{b,self,w,t,p,f,a}
    return ScopedSourceGenericTriggerInitiallyKnown(b,self,w)
}
func ScopedSourceGenericTriggerInitiallyKnown[N,Typ,E,V,Q any](b *GenericTriggerGeneratorBase[N,Typ,E,V,Q],self any,w *ScopedSourceGenericTriggerInitWitness)bool{
    if b==nil||b.sourceInitial==nil||b.sourceNativeInitialized||!w.known(){return false}
    o:=b.sourceInitial
    return o.base==b&&sourceGenericTriggerSelfSame(o.self,self)&&sourceGenericTriggerSelfSame(b.Self(),self)&&o.witness==w&&w.knownOpaque(o.triggerSet)&&w.knownOpaque(o.possible)&&w.knownOpaque(o.forbidden)&&w.knownOpaque(o.nextUnique)
}
func(b *GenericTriggerGeneratorBase[N,Typ,E,V,Q])requireOrdinarySourceTriggerGenerator(){if b.sourceInitial!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source GenericTriggerGenerator native entry held"})}}
