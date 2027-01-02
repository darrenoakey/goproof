// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Expression.scala306–310, Strategy.scala TopDown/
// Innermost and Rewritable.scala40–94. Actual unmatched Outline
// FieldAccessPredicate first-list loc then Option, using the same
// already reviewed Silver Option carrier and constructor mirror.
package scalasilver

import (
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

// Both selected actual unmatched Outline strategies map the same
// first-list product, but their recursive rule/context hooks remain
// distinct. Actual Some payload is mapped and Some is recreated;
// None remains canonical source value, not derived Perm().
func sourceOutlineMapFieldAccessPredicate(e *vpr.FieldAccessPredicate,
    mapChild func(vpr.Node)(vpr.Node,bool))(vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(e)||mapChild==nil{return nil,false}
    if vpr.ScopedSourceAccessPermissionMarked(e){
        return vpr.ScopedSourceRewriteLowerAccessChildren(e,func(child vpr.Exp)(vpr.Exp,bool){
            mapped,known:=mapChild(child);if !known{return nil,false}
            exp,ok:=mapped.(vpr.Exp);return exp,ok
        },func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
    }
    loc,permission,known:=vpr.ScopedSourceFieldAccessPredicateReadChildren(e)
    if !known{return nil,false}
    mappedLoc,known:=mapChild(loc)
    if !known{return nil,false}
    mappedPermission:=rt.None[vpr.Exp]()
    if child,defined:=permission.Unpack();defined{
        result,known:=mapChild(child)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp)
        if !ok{return nil,false}
        mappedPermission=rt.Some(exp)
    }
    // Actual withChildren re-reads original lazy product List and
    // compares location first. No Option slot demand if unequal.
    retained:=e.Children()
    if len(retained)!=2{return nil,false}
    oldLoc,ok:=retained[0].(*vpr.FieldAccess)
    if !ok{return nil,false}
    same,known:=SourceCauseNodeEqual(oldLoc,mappedLoc)
    if !known{return nil,false}
    if same{
        oldPermission,ok:=retained[1].(rt.Option[vpr.Exp])
        if !ok{return nil,false}
        same,known=vpr.ScopedSourceExpOptionEqual(oldPermission,mappedPermission,func(a,b vpr.Exp)(bool,bool){
            return SourceCauseNodeEqual(a,b)
        })
        if !known{return nil,false}
    }
    if same{return e,true}
    concrete,ok:=mappedLoc.(*vpr.FieldAccess)
    if !ok{return nil,false}
    return vpr.ScopedSourceRebuildFieldAccessPredicate(e,concrete,mappedPermission)
}
