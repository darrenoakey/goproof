// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala720–727/757–761 selected heap operator branches.
package silver
func sourceTypeCheckerOtherHeapSpecial(x *TypeChecker,op POpApp)(bool,bool){
    switch p:=op.(type){
    case *PUnfolding:
        return true,sourceTypeCheckerPredicateAccess(x,p.Acc(),"abstract predicates cannot be unfolded")
    case *PApplying:
        return true,sourceTypeCheckerMagicWand(x,p.Wand())
    case *PAsserting:
        return true,true // original default case after purity
    case *PCurPerm:
        owner,known:=sourceTypeCheckerFields(x);if !known{return true,false}
        if owner.permBan.IsDefined(){
            repeated,known:=sourceTypeCheckerFields(x);if !known{return true,false}
            text:=repeated.permBan.Get()+" are not allowed to contain `perm` expressions"
            return true,sourceTypeCheckerIssueSimpleError(x,op,op,func()(string,bool){return text,true})
        }
        return true,true
    default:return false,true
    }
}
