// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Actual selected OpenJDK21 Runtime.java e77bf4c4,
// Runtime.c fb07ceaa and HotSpot jvm.cpp 9f5327eb. Source-only
// currentRuntime singleton and availableProcessors boundary.
// Physical os::active_processor_count provider and class publication
// are not substituted by native Go NumCPU or host inspection.
package silicon

type sourceDirectConfigRuntimeWitness struct {
    RuntimeClass func()(first,known bool)
    activeProcessorCount func()(int32,bool)
}
func(w *sourceDirectConfigRuntimeWitness) known() bool {
    return w!=nil && w.RuntimeClass!=nil && w.activeProcessorCount!=nil
}
type sourceDirectConfigRuntimeOwner struct {
    self *sourceDirectConfigRuntimeOwner
    witness *sourceDirectConfigRuntimeWitness
}

var sourceDirectConfigCurrentRuntime *sourceDirectConfigRuntimeOwner

// Original static final currentRuntime=new Runtime(), with private
// empty constructor. Actual class-initialization witness is mandatory;
// this source object does not authorize runtime access by itself.
func sourceDirectConfigGetRuntime(w *sourceDirectConfigRuntimeWitness) (*sourceDirectConfigRuntimeOwner,bool) {
    if !w.known() { return nil,false }
    first,known:=w.RuntimeClass()
    if !known { return nil,false }
    if first {
        if sourceDirectConfigCurrentRuntime!=nil { return nil,false }
        owner:=&sourceDirectConfigRuntimeOwner{witness:w}
        owner.self=owner
        sourceDirectConfigCurrentRuntime=owner
    }
    owner:=sourceDirectConfigCurrentRuntime
    if owner==nil || owner.self!=owner || owner.witness!=w { return nil,false }
    return owner,true
}

// Java Runtime.availableProcessors native JNI -> JVM_ActiveProcessorCount
// -> os::active_processor_count. Actual provider must be the latter
// source/platform owner; this layer performs no physical CPU query.
func(o *sourceDirectConfigRuntimeOwner) sourceAvailableProcessors() (int32,bool) {
    if o==nil || o.self!=o || o!=sourceDirectConfigCurrentRuntime ||
        !o.witness.known() { return 0,false }
    value,known:=o.witness.activeProcessorCount()
    // Original public Runtime contract: never less than one processor.
    if !known || value<1 { return 0,false }
    return value,true
}

func sourceDirectConfigProcessorCount(w *sourceDirectConfigRuntimeWitness) (int32,bool) {
    owner,known:=sourceDirectConfigGetRuntime(w)
    if !known { return 0,false }
    return owner.sourceAvailableProcessors()
}
