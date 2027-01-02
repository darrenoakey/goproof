// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 ExprTyping.scala:511.
// Scala 2.13.18 SetOps.intersect, immutable SetBuilderImpl and Set2.filterImpl
// use the previously reviewed shared literal compact Set kernel.
package implementation

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

func scopedSourceArithmeticSetEqual(l,r st.Type)(bool,bool){
    lc,ls,lk:=st.ScopedSourceArithmeticTypeClass(l)
    rc,rs,rk:=st.ScopedSourceArithmeticTypeClass(r)
    if !lk||!rk{return false,false}
    if lc!=rc{return false,true}
    if l==r{return true,true}
    if ls&&rs{return true,true}
    // Only existing independently qualified same-class Type products.
    // Same-class unsupported products are technical, never raw fallback.
    return scopedProofDemandTypeEqual(l,r)
}

// Set(l,r).intersect(Set(UnboundedFloatT,Float32T,Float64T)).nonEmpty.
// Both sets are produced completely before filter. Set2.filterImpl
// demands both member callbacks, not a short-circuit Float predicate.
func scopedSourceHasFloatingOperand(l,r st.Type)bool{
    ops,known:=scalachamp.NewOps(
        func(st.Type)(uint32,bool){return 0,false},
        scopedSourceArithmeticSetEqual,
        func(st.Type,st.Type)(bool,bool){return false,false})
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual arithmetic compact Set ops"})}
    build:=func(values ...st.Type)scalachamp.Set[st.Type]{
        builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual arithmetic Set builder"})}
        for _,value:=range values{
            if !builder.Add(value){panic(scopedReceiverCollectionUnavailable{stage:"actual arithmetic compact Set.addOne"})}
        }
        return builder.Result()
    }
    operands:=build(l,r)
    floats:=build(st.UnboundedFloatT,st.Float32T,st.Float64T)
    intersection,known:=operands.Filter(floats.Contains,false)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual arithmetic compact Set.intersect"})}
    return intersection.Len()!=0
}
