// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AdvancedMemberSet.scala union at
// baa53cceb32035d0edf36bad9f132a92a16d8d06, and Scala 2.13.18 immutable
// Map.ImmutableKeySet, HashMap.HashKeySet, SetOps.concat and Set.from.
// Dormant prefix only: the mapped collection, unzip and duplicate union
// require additional exact source product and collection operations.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// Both internal.keySet operands are immutable map key views, except that
// empty HashMap.keySet is Set.empty. None is a compact Set1-4 or HashSet.
// SetOps.concat therefore uses fromSpecific(View.Concat(left,right)).
// Set.from builds a generic Set from the view in actual keysIterator order.
// It does not prepend a sorted key list, reuse a map root or use immutable
// per-key incl in place of SetBuilder's fifth-element promotion.
func preparedMemberUnionKeys[M st.TypeMember](left,right *PreparedAdvancedMemberSet[M]) (scalachamp.Set[MemberNameReference],bool) {
    var zero scalachamp.Set[MemberNameReference]
    if left==nil||!left.UsesMemberNameDomain(left.domain)||!right.UsesMemberNameDomain(left.domain){return zero,false}
    builder,ok:=scalachamp.NewBuilder(left.domain.names,scalachamp.SetFactory)
    if !ok{return zero,false}
    add:=func(entry scalachamp.MapEntry[MemberNameReference,*Record[M]])bool{
        return builder.Add(entry.Key)
    }
    if !left.internal.Each(add)||!right.internal.Each(add){return zero,false}
    return builder.Result(),true
}

// Fresh source Tuple2(k,record) and Some(k) are represented separately;
// nil duplicate denotes the singleton None. The chosen existing Tuple3
// reference is retained exactly, rather than copied or reconstructed.
type preparedMemberUnionBinding[M st.TypeMember] struct {
    name MemberNameReference
    record *Record[M]
}
type preparedMemberUnionSome struct { name MemberNameReference }
type preparedMemberUnionPair[M st.TypeMember] struct {
    binding *preparedMemberUnionBinding[M]
    duplicate *preparedMemberUnionSome
}

// The original keys.map function, traversed in the just-built Set's
// actual iterator order. The consumer must insert each fresh pair before
// requesting the next source key, using the map result's actual factory.
// The consumer receives source operands for that insertion, not an
// already-built mapped Set. No map/unzip/flatten result is claimed.
// Unknown lookup/insertion returns technical unavailability, not absence.
func preparedMemberUnionWinnerPairs[M st.TypeMember](left,right *PreparedAdvancedMemberSet[M],
    emit func(*preparedMemberUnionPair[M])bool,
) bool {
    if emit==nil{return false}
    keys,ok:=preparedMemberUnionKeys(left,right)
    if !ok{return false}
    return preparedMemberUnionWinnerPairsForKeys(left,right,keys,emit)
}

// The built keys collection is also the source of map's actual factory.
// Retain this exact Set instead of rebuilding it to obtain its traversal.
func preparedMemberUnionWinnerPairsForKeys[M st.TypeMember](left,right *PreparedAdvancedMemberSet[M],
    keys scalachamp.Set[MemberNameReference],emit func(*preparedMemberUnionPair[M])bool,
) bool {
    return keys.Each(func(k MemberNameReference)bool{
        l,leftFound,known:=left.internal.Get(k)
        if !known{return false}
        r,rightFound,known:=right.internal.Get(k)
        if !known{return false}
        if (leftFound&&l==nil)||(rightFound&&r==nil){return false}
        switch {
        case leftFound&&rightFound:
            selected:=r
            if l.Length<r.Length{selected=l}
            binding:=&preparedMemberUnionBinding[M]{name:k,record:selected}
            var duplicate *preparedMemberUnionSome
            if l.Length==r.Length{duplicate=&preparedMemberUnionSome{name:k}}
            return emit(&preparedMemberUnionPair[M]{binding:binding,duplicate:duplicate})
        case leftFound:
            return emit(&preparedMemberUnionPair[M]{binding:&preparedMemberUnionBinding[M]{name:k,record:l}})
        case rightFound:
            return emit(&preparedMemberUnionPair[M]{binding:&preparedMemberUnionBinding[M]{name:k,record:r}})
        default:
            util.Violation("Key not used by operand of union")
            return false
        }
    })
}
