// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Gobra TypeIdentity.scala 43–49 selected actual StructT ListMap zip.
// Both retained ListMap sizes already equal; zip finishes ordered
// pairs before forall. Source class patterns only after prior fields.
package implementation

import st "gobra-direct/frontend/info/base"

func scopedSourceStructClauseZipIdentity(left,right st.StructClauseListMap,identical func(st.Type,st.Type)bool)bool{
    ls,rs:=left.Entries(),right.Entries()
    n:=len(ls)
    if len(rs)<n{n=len(rs)}
    type pair struct{left,right st.StructClauseEntry}
    zipped:=make([]pair,n)
    for i:=range zipped{zipped[i]=pair{ls[i],rs[i]}}
    for _,p:=range zipped{
        lc,rc:=p.left.Clause,p.right.Clause
        if p.left.Name!=p.right.Name||lc.IsGhost()!=rc.IsGhost()||!identical(lc.Typ(),rc.Typ()){return false}
        switch lc.(type){
        case *st.StructFieldT:
            if _,ok:=rc.(*st.StructFieldT);!ok{return false}
        case *st.StructEmbeddedT:
            if _,ok:=rc.(*st.StructEmbeddedT);!ok{return false}
        default:return false
        }
    }
    return true
}
