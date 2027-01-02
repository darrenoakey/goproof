// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala306–321 and Nodes.scala PredicateAccessPredicate,
// AccessPredicate and Typed arms; actual source lower permission Option.
package silver

import(
    "fmt"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceAccessNodesPair struct{loc ResourceAccess;perm Exp}
func sourceAccessOptionSubnodes(a AccessPredicate)(*scopedSourceTriggerList[Node],bool){
    option,known:=ScopedSourceAccessPermissionOption(a)
    if !known{return nil,false}
    var nodes *scopedSourceTriggerList[Node]
    switch x:=a.(type){
    case *PredicateAccessPredicate:
        // Original loc singleton List ++ permExp.toSeq; Option's
        // iterable conversion delegates to actual Nil/Some.toList.
        nodes=sourceTriggerListCons[Node](x.Loc(),nil)
        var permission *scopedSourceTriggerList[Node]
        if option.IsDefined(){permission=sourceTriggerListCons[Node](option.Get(),nil)}
        nodes=sourceTriggerListConcat(nodes,permission)
    case *FieldAccessPredicate:
        // Actual AccessPredicate.unapply uses derived perm, NOT
        // the original first-list optional permission.
        extracted:=sourceoption.Some(&sourceAccessNodesPair{x.Loc(),x.Perm()})
        pair:=extracted.Get()
        nodes=sourceTriggerListCons[Node](pair.loc,sourceTriggerListCons[Node](pair.perm,nil))
    default:return nil,false
    }
    typ:=a.Typ()
    if !sourcePureFunctionNodeOwned(typ){return nil,false}
    return sourceTriggerListAppend(nodes,typ),true
}
func sourceAccessOptionCheck(a AccessPredicate)[]*ConsistencyError{
    if _,known:=ScopedSourceAccessPermissionOption(a);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source access permission check owner"})}
    var owner *scopedSourceAccessPermissionOption
    var cell *rt.Lazy[[]*ConsistencyError]
    switch x:=a.(type){
    case *FieldAccessPredicate:owner=x.sourcePermissionOption;cell=&x.check
    case *PredicateAccessPredicate:owner=x.sourcePermissionOption;cell=&x.check
    default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source access permission check class"})
    }
    result,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
        perm:=a.Perm()
        // Actual Type.isSubtype(Perm) has no Domain pair or Wand/Bool
        // special case for this second type; original fallback equality.
        valid,known:=SourceTypeEqual(perm.Typ(),Perm)
        if !known{return nil,false}
        var errors *scopedSourceTriggerList[*ConsistencyError]
        if !valid{
            message:=fmt.Sprintf("Permission amount parameter of access predicate must be of Perm type, but found %s",rt.Str(a.Perm().Typ()))
            errors=sourceTriggerListCons(NewConsistencyError(message,a.Perm().Pos()),nil)
        }
        owner.check=errors
        owner.checkKnown=true
        return sourceTriggerListValues(errors),true
    },func(native []*ConsistencyError)bool{
        if !owner.checkKnown{return false}
        values:=sourceTriggerListValues(owner.check)
        if len(values)!=len(native){return false}
        for i,e:=range values{if native[i]!=e{return false}}
        return true
    })
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source access permission check"})}
    return result
}
