// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
package silicon
import("strconv";"gobra-direct/viper/rt";"gobra-direct/viper/silver")
type sourceForallModuleWitness struct{
    self *sourceForallModuleWitness
    module func(*ForallT)(first,known bool)
    atomicClass func()bool
    // Actual JDK AtomicInteger/Unsafe owner and getAndAddInt operation,
    // not a guessed native counter outcome or synthetic identity.
    newAtomic func()(any,bool)
    atomicKnown func(any)bool
    unsafeAccess func(any)bool
    getIntVolatile func(any)(int32,bool)
    weakCompareAndSetInt func(any,int32,int32)(bool,bool)
}
type sourceForallModuleOwner struct{
    self *ForallT;witness *sourceForallModuleWitness;counter any
    expected int32
    stringLazy rt.Lazy[string]
    stringKnown bool
}
func(w *sourceForallModuleWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.atomicClass!=nil&&w.newAtomic!=nil&&w.atomicKnown!=nil&&w.unsafeAccess!=nil&&w.getIntVolatile!=nil&&w.weakCompareAndSetInt!=nil}
func sourceForallModuleKnown(f *ForallT)bool{
    if f==nil||f!=Forall||f.sourceForall==nil{return false};o:=f.sourceForall
    return o.self==f&&o.witness.known()&&o.counter!=nil&&o.witness.atomicKnown(o.counter)
}
func sourceForallModule(w *sourceForallModuleWitness)(*ForallT,bool){
    if !w.known(){return nil,false};f:=Forall
    first,k:=w.module(f);if !k{return nil,false}
    if !first{return f,sourceForallModuleKnown(f)&&f.sourceForall.witness==w}
    if f.sourceForall!=nil||f.sourceForallNativeAccessed||!w.atomicClass(){return nil,false}
    // Original private eager new AtomicInteger() default value 0.
    a,k:=w.newAtomic();if !k||a==nil||!w.atomicKnown(a){return nil,false}
    f.sourceForall=&sourceForallModuleOwner{self:f,witness:w,counter:a,expected:0}
    return f,sourceForallModuleKnown(f)
}
func sourceForallDefaultName(f *ForallT)(string,bool){
    if !sourceForallModuleKnown(f){return "",false};o:=f.sourceForall
    // Original getAndIncrement -> Unsafe.getAndAddInt(...,1), signed
    // int previous value and increment including wraparound.
    if !o.witness.unsafeAccess(o.counter){return "",false}
    var n int32
    for{v,k:=o.witness.getIntVolatile(o.counter);if !k{return "",false};n=v
        swapped,k:=o.witness.weakCompareAndSetInt(o.counter,v,v+1);if !k{return "",false};if swapped{break}
    }
    if n!=o.expected{return "",false};o.expected=n+1
    return "quant-u-"+strconv.FormatInt(int64(n),10),true
}
func sourceForallString(f *ForallT)(string,bool){
    if !sourceForallModuleKnown(f){return "",false};o:=f.sourceForall
    return o.stringLazy.GetQualified(func()(string,bool){o.stringKnown=true;return "QA",true},func(s string)bool{return o.stringKnown&&s=="QA"})
}
func(f *ForallT)requireOrdinarySourceForall(){
    if f.sourceForall!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Forall native entry held"})};f.sourceForallNativeAccessed=true
}
