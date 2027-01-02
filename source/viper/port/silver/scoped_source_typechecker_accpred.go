// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala615–621/733–749 actual PAccPred special check
// after independent argument validity/purity; selected warning.
package silver
func sourceTypeCheckerSpecificPermAmounts(e PExp)(bool,bool){
    if !sourcePNodeOwned(e){return false,false}
    switch x:=e.(type){
    case *PCondExp:
        if _,known:=sourceParserOpFields(x);!known{return false,false}
        left,known:=sourceTypeCheckerSpecificPermAmounts(x.Thn());if !known||left{return left,known}
        return sourceTypeCheckerSpecificPermAmounts(x.Els())
    case *PWildcard,*PNoPerm:return false,true
    default:return true,true
    }
}
func sourceTypeCheckerAccPredSpecial(x *TypeChecker,acc *PAccPred)bool{
    // Original direct loc match, actual isPredicate getter only
    // selected PCall, otherwise diagnostic at captured location.
    loc,known:=sourceAccPredLocation(acc);if !known{return false}
    valid:=false
    switch l:=loc.(type){
    case *PFieldAccess:valid=true
    case *PCall:
        valid,known=sourceParserCallIsPredicate(l);if !known{return false}
    }
    if !valid{
        if !sourceTypeCheckerIssueSimpleError(x,acc,loc,func()(string,bool){return "specified location is not a field nor a predicate",true}){return false}
    }
    // Independent actual Option.map getter and Some guard after
    // prior diagnostic (which changes expression type only).
    p,known:=sourceParserAccPredPermExp(acc);if !known{return false}
    if p.IsDefined(){
        pe:=p.Get()
        if _,isFunction:=x.curMember.(*PFunction);isFunction&&x.warnAboutFunctionPermAmounts{
            specific,known:=sourceTypeCheckerSpecificPermAmounts(pe);if !known{return false}
            if specific{
                msg:="Function contains specific permission amount that will be treated like wildcard if it is positive and none otherwise."
                return sourceTypeCheckerRecordWithSeverity(x,pe,func()(string,bool){return msg,true},false)
            }
        }
    }
    return true
}
