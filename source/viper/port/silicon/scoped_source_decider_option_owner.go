// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Source: Silicon Decider.scala170-171,235-247,265.
// Dormant selected source option owner on actual DefaultDecider.
package silicon

import (
    "gobra-direct/viper/deps/scala21318treeseqmap"
    "gobra-direct/viper/silver"
)

// The original two mutable variables, each initially the actual
// canonical insertion TreeSeqMap.empty. No ordinary option maps are
// initialized in this explicitly selected private constructor.
type sourceDeciderOptionOwner struct{
    owner *AbstractDeciderBase
    options,reset *scala21318treeseqmap.ConfigTreeSeqMap
    pendingMap *scala21318treeseqmap.ConfigMapPrefix
    pendingInput *scala21318treeseqmap.ConfigPair
    pendingProver Prover
    pendingReset *scala21318treeseqmap.ConfigIterator
    pendingResetInput *scala21318treeseqmap.ConfigPair
    pendingResetProver Prover
}
func newSourceDeciderOptionOwner(b *AbstractDeciderBase)*sourceDeciderOptionOwner{
    return &sourceDeciderOptionOwner{owner:b,
        options:scala21318treeseqmap.EmptyConfigMap(),
        reset:scala21318treeseqmap.EmptyConfigMap()}
}

// No active provider calls this; the same concrete DefaultDecider
// and enclosing provider are retained, not a separate fake decider.
func newScopedSourceDefaultDeciderT(provider DefaultDeciderProvider)*DefaultDeciderT{
    x:=&DefaultDeciderT{}
    x.initAbstractDecider(x,provider,true)
    return x
}
func(b *AbstractDeciderBase) requireOrdinaryOptionOwner(){
    if b.sourceOptionOwner!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"unqualified ordinary Decider option/lifecycle entry on source owner"})}
}
func(b *AbstractDeciderBase) sourceOptionsOwner()*sourceDeciderOptionOwner{
    o:=b.sourceOptionOwner
    if o==nil||o.owner!=b{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider option owner"})}
    return o
}

// Actual setProverOptions first assignment, strict map loop, zero-
// callback result and resetOptions concat. Nonempty source callback
// is an explicit technical frontier, not a successful operation.
func(b *AbstractDeciderBase) scopedSourceSetProverOptionsPrefix(options *scala21318treeseqmap.ConfigTreeSeqMap){
    o:=b.sourceOptionsOwner()
    if o.pendingMap!=nil||o.pendingReset!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider incomplete option callback"})}
    o.options=o.options.ConcatMap(options)
    mapped:=o.options.BeginStrictMapPrefix()
    input,hasInput:=mapped.NextCallbackInput()
    if hasInput{
        // Original case (k,v) => (k,_prover.setOption(k,v)):
        // retain actual binding and actual receiver at the callback
        // boundary. No guessed old String or solver operation.
        o.pendingMap=mapped
        o.pendingInput=input
        o.pendingProver=b.prover_
        panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider map setOption effect/return ownership"})
    }
    // Genuine zero-callback strict map path: actual fresh Builder
    // result, then resetOptions ++ existing resetOptions assignment.
    resetOptions:=mapped.ResultAfterExhaustion()
    o.reset=resetOptions.ConcatMap(o.reset)
}

// Actual source getter returns the same retained immutable map.
func(b *AbstractDeciderBase) scopedSourceGetProverOptions()*scala21318treeseqmap.ConfigTreeSeqMap{
    return b.sourceOptionsOwner().options
}

// Decider.scala243-247: actual resetOptions.foreach then two original
// assignments. The admitted empty-iterator path performs both canonical
// empty assignments, in order. Nonempty retains first callback input and
// actual receiver, never invents acknowledgement or executes a solver.
func(b *AbstractDeciderBase) scopedSourceResetProverOptionsPrefix(){
    o:=b.sourceOptionsOwner()
    if o.pendingMap!=nil||o.pendingReset!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider incomplete option callback"})}
    iter:=o.reset.Iterator()
    if iter.HasNext(){
        input:=iter.Next()
        o.pendingReset=iter
        o.pendingResetInput=input
        o.pendingResetProver=b.prover_
        panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider reset foreach setOption effect ownership"})
    }
    o.reset=scala21318treeseqmap.EmptyConfigMap()
    o.options=scala21318treeseqmap.EmptyConfigMap()
}
