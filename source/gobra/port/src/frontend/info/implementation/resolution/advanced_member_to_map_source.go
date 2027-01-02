// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra AdvancedMemberSet.scala toMap, immutable.Map.transform.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
)

// PrepareToMap is the source internal.transform((_,value)=>value._1),
// preserving the actual collection factory/key representatives and
// iteration order. Its selected values are original native member objects,
// never a native Go map snapshot. The original boxed Tuple3 and its member
// are distinct source classes, so their reference identity is false.
func (s *PreparedAdvancedMemberSet[M]) PrepareToMap(memberSame func(M,M)(bool,bool)) (scalachamp.Map[MemberNameReference,M],bool) {
    var zero scalachamp.Map[MemberNameReference,M]
    if s==nil||!s.UsesMemberNameDomain(s.domain)||memberSame==nil{return zero,false}
    ops,ok:=scalachamp.NewMapOps(s.domain.names,memberSame)
    if !ok{return zero,false}
    out,_,known:=scalachamp.MapTransform(s.internal,ops,
        func(_ MemberNameReference,r *Record[M])(M,bool){
            if r==nil{var no M;return no,false}
            return r.Member,true
        },
        func(M,*Record[M])(bool,bool){return false,true},
        func(*Record[M],M)(bool,bool){return false,true})
    return out,known
}
