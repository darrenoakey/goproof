// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Actual selected Outline retained PredicateAccess args/name and
// PredicateAccessPredicate loc/Option with original strategy callback.
package scalasilver
import (
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)
func sourceOutlineMapPredicateAccess(x *vpr.PredicateAccess,mapChild func(vpr.Node)(vpr.Node,bool))(vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(x)||mapChild==nil{return nil,false}
    args,name,known:=vpr.ScopedSourcePredicateAccessReadChildren(x)
    if !known{return nil,false}
    mapped,known:=args.Map(func(arg vpr.Exp)(vpr.Exp,bool){
        result,known:=mapChild(arg)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp);return exp,ok
    })
    if !known{return nil,false}
    same,known:=vpr.ScopedSourcePredicateAccessChildrenEqual(x,mapped,name,func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
    if !known{return nil,false}
    if same{return x,true}
    return vpr.ScopedSourceRebuildPredicateAccess(x,mapped,name)
}
func sourceOutlineMapPredicateAccessPredicate(x *vpr.PredicateAccessPredicate,mapChild func(vpr.Node)(vpr.Node,bool))(vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(x)||mapChild==nil{return nil,false}
    if vpr.ScopedSourceAccessPermissionMarked(x){
        return vpr.ScopedSourceRewriteLowerAccessChildren(x,func(child vpr.Exp)(vpr.Exp,bool){
            mapped,known:=mapChild(child);if !known{return nil,false}
            exp,ok:=mapped.(vpr.Exp);return exp,ok
        },func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
    }
    loc,perm,known:=vpr.ScopedSourcePredicateAccessPredicateReadChildren(x)
    if !known{return nil,false}
    mappedLoc,known:=mapChild(loc)
    if !known{return nil,false}
    mappedPerm:=rt.None[vpr.Exp]()
    if child,defined:=perm.Unpack();defined{
        result,known:=mapChild(child)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp)
        if !ok{return nil,false}
        mappedPerm=rt.Some(exp)
    }
    retained:=x.Children()
    if len(retained)!=2{return nil,false}
    oldLoc,ok:=retained[0].(*vpr.PredicateAccess)
    if !ok{return nil,false}
    same,known:=SourceCauseNodeEqual(oldLoc,mappedLoc)
    if !known{return nil,false}
    if same{
        oldPerm,ok:=retained[1].(rt.Option[vpr.Exp])
        if !ok{return nil,false}
        same,known=vpr.ScopedSourceExpOptionEqual(oldPerm,mappedPerm,func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
        if !known{return nil,false}
    }
    if same{return x,true}
    concrete,ok:=mappedLoc.(*vpr.PredicateAccess)
    if !ok{return nil,false}
    return vpr.ScopedSourceRebuildPredicateAccessPredicate(x,concrete,mappedPerm)
}
