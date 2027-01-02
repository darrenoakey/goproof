// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// OpenJDK jdk-21+35 AtomicReference.java b2c692df, VarHandle.java
// 2ffa75cf, MethodHandles.java 65da1cc9 (GPLv2 Classpath exception).
// Selected inherited AtomicReference source operations for Scala
// DefaultPromise and Transformation. The physical field/VarHandle
// identity and Java memory semantics belong to actual VM provider.
// No ordinary atomics, reflection fallback or native execution.
package backend

type sourcePromiseAtomicStatic struct {
    self *sourcePromiseAtomicStatic
    valueHandle any
    initialized bool
}
type sourcePromiseAtomicStaticEffects struct {
    lookup func()(any,bool)
    atomicReferenceClass func()(any,bool)
    objectClass func()(any,bool)
    findVarHandle func(any,any,string,any)(any,bool)
}

// Original static VALUE field, successful selected initialization only.
// ReflectiveOperationException/ExceptionInInitializerError remain held
// until actual thrown identity and inherited constructor can be supplied.
func sourcePromiseInitAtomicStatic(s *sourcePromiseAtomicStatic,w *sourcePromiseAtomicStaticEffects)bool {
    if s==nil || s.self!=s || s.initialized || w==nil || w.lookup==nil { return false }
    lookup,known:=w.lookup()
    if !known || w.atomicReferenceClass==nil { return false }
    class,known:=w.atomicReferenceClass()
    if !known || w.objectClass==nil { return false }
    object,known:=w.objectClass()
    if !known || w.findVarHandle==nil { return false }
    value,known:=w.findVarHandle(lookup,class,"value",object)
    if !known || value==nil { return false }
    s.valueHandle=value
    s.initialized=true
    return true
}

type sourcePromiseAtomicFieldEffects struct {
    self *sourcePromiseAtomicFieldEffects
    statics *sourcePromiseAtomicStatic
    // The original declaring-class volatile field on this exact actual
    // subclass object. Inheritance does not allocate a second reference.
    putInitial func(*sourceDefaultPromise,sourcePromiseState)bool
    getVolatile func(*sourceDefaultPromise)(sourcePromiseState,bool)
    varHandleCompareAndSet func(any,*sourceDefaultPromise,sourcePromiseState,sourcePromiseState)(bool,bool)
}
func(w *sourcePromiseAtomicFieldEffects) known()bool {
    return w!=nil && w.self==w && w.statics!=nil && w.statics.self==w.statics && w.statics.initialized && w.statics.valueHandle!=nil &&
        w.putInitial!=nil && w.getVolatile!=nil && w.varHandleCompareAndSet!=nil
}

// AtomicReference(initialValue) { value = initialValue; }
// Retain one base view belonging to the actual DefaultPromise subtype.
func sourcePromiseAtomicReferenceInit(p *sourceDefaultPromise,initial sourcePromiseState,w *sourcePromiseAtomicFieldEffects)(*sourcePromiseAtomicReference,bool) {
    if p==nil || p.self!=p || p.atomic!=nil || !w.known() { return nil,false }
    if !w.putInitial(p,initial) { return nil,false }
    v:=&sourcePromiseAtomicReference{owner:p}
    v.self=v
    v.get=func()(sourcePromiseState,bool) {
        if p.atomic!=v || !w.known() { return nil,false }
        // Original get(): return value.
        return w.getVolatile(p)
    }
    v.compareAndSet=func(expected,next sourcePromiseState)(bool,bool) {
        if p.atomic!=v || !w.known() { return false,false }
        // Original VALUE.compareAndSet(this,expectedValue,newValue).
        return w.varHandleCompareAndSet(w.statics.valueHandle,p,expected,next)
    }
    return v,true
}

// Bind both actual selected superclass constructor occurrences to the
// same source AtomicReference class owner, without replacing an existing
// concrete owner. Physical field effects remain mandatory and unbound.
func sourcePromiseBindAtomicOwner(m *sourcePromiseMapEffects,u *sourceBackendFutureUnitEffects,w *sourcePromiseAtomicFieldEffects)bool {
    if m==nil || u==nil || m.newAtomic!=nil || u.atomic!=nil || !w.known() { return false }
    construct:=func(p *sourceDefaultPromise,initial sourcePromiseState)(*sourcePromiseAtomicReference,bool) {
        return sourcePromiseAtomicReferenceInit(p,initial,w)
    }
    m.newAtomic=construct
    u.atomic=construct
    return true
}
