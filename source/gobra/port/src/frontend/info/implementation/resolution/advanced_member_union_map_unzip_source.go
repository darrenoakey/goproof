// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala union at
// baa53cceb32035d0edf36bad9f132a92a16d8d06, and Scala 2.13.18
// StrictOptimizedIterableOps.map and unzip; immutable.Set and HashSet.
// Dormant source phase only; no complete AdvancedMemberSet union returned.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

// Retain the actual two collection results of unzip, not a guessed map
// plus duplicate vector. Their source factory and iteration order are
// needed by subsequent toMap and duplicates concat/flatten.
type preparedMemberUnionUnzipped[M st.TypeMember] struct {
    bindings scalachamp.Set[*preparedMemberUnionBinding[M]]
    options scalachamp.Set[*preparedMemberUnionSome]
}

// keys.map { ... }.unzip in source order. Every original record, including
// losers and overwritten products, must be admitted before source traversal.
// The actual keys Set determines the mapping builder's factory; the mapped
// Set (not the keys Set or its cardinality) determines both unzip builders.
// Scala nonempty compact Set and HashSet perform strict interleaved unzip;
// empty generic Set has no entries, so its inherited view-based unzip builds
// the same two generic empty sets without invoking any projection.
// No callback, unknown name reference or source product is inferred.
func preparedMemberUnionMapUnzip[M st.TypeMember](left,right *PreparedAdvancedMemberSet[M],
    law preparedMemberUnionProductLaw[M],
) (preparedMemberUnionUnzipped[M],bool) {
    var zero preparedMemberUnionUnzipped[M]
    if !law.admitOperand(left)||!law.admitOperand(right){return zero,false}
    if left.domain!=right.domain{return zero,false}
    keys,ok:=preparedMemberUnionKeys(left,right)
    if !ok{return zero,false}
    carriers,ok:=preparedMemberUnionCarrierOps(law)
    if !ok{return zero,false}
    pairs,ok:=scalachamp.NewBuilder(carriers.pairs,keys.Factory())
    if !ok||!preparedMemberUnionWinnerPairsForKeys(left,right,keys,pairs.Add){return zero,false}
    mapped:=pairs.Result()

    first,ok:=scalachamp.NewBuilder(carriers.bindings,mapped.Factory())
    if !ok{return zero,false}
    second,ok:=scalachamp.NewBuilder(carriers.options,mapped.Factory())
    if !ok{return zero,false}
    if !mapped.Each(func(pair *preparedMemberUnionPair[M])bool{
        if !first.Add(pair.binding){return false}
        return second.Add(pair.duplicate)
    }){return zero,false}
    return preparedMemberUnionUnzipped[M]{bindings:first.Result(),options:second.Result()},true
}
