// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala820–851 actual selected source quantified body,
// variables/trigger callbacks and independent substitution List.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceTypeCheckerQuantifierTerms(x *TypeChecker,q PQuantifier)bool{
    o,known:=sourcePQuantifierFields(q);if !known{return false}
    return sourcewriterlist.Forall(o.triggers,func(t *PTrigger)bool{
        terms,known:=sourcePTriggerTerms(t);if !known{return false}
        return sourcewriterlist.Forall(terms,func(e PExp)bool{
            return sourceTypeCheckerCheckSimpleTop(x,e,sourceoption.None[PType]())
        })
    })
}
func sourceTypeCheckerQuantifierSubs(q PQuantifier)bool{
    actual,known:=sourceParserExpressionSubSeq(q.Body());if !known{return false}
    // Original body.typeSubstitutions.toList (retained List or
    // fresh copy of mutable deque), then independent strict distinct.
    list,known:=actual.toList();if !known{return false}
    distinct,known:=sourceParserDistinctSubstitutions(list);if !known{return false}
    return sourceParserBinderSetSubs(q,distinct)
}
func sourceTypeCheckerCheckQuantifier(x *TypeChecker,q PQuantifier)bool{
    if _,known:=sourcePQuantifierFields(q);!known{return false}
    checker,known:=sourceTypeCheckerFields(x);if !known{return false}
    if fp,ok:=q.(*PForPerm);ok{
        if !checker.permBan.IsEmpty(){
            if !sourceTypeCheckerIssueSimpleError(x,q,q,func()(string,bool){
                return checker.permBan.Get()+" are not allowed to contain `forperm` expressions",true
            }){return false}
        }
        old:=x.curMember;x.curMember=q
        vars,known:=sourcePQuantifierVars(q);if !known{return false}
        if !sourcewriterlist.Forall(vars,func(v *PLogicalVarDecl)bool{return sourceTypeCheckerCheckType(x,v.Typ())}){return false}
        checker,known=sourceTypeCheckerFields(x);if !known{return false}
        oldPermBan:=checker.permBan
        if !sourceTypeCheckerSetPermBan(x,sourceoption.Some("forperm quantifier bodies")){return false}
        if !sourceTypeCheckerCheckExpr(x,q.Body(),TypeHelper.Bool()){return false}
        if !sourceTypeCheckerSetPermBan(x,oldPermBan){return false}
        if !sourceTypeCheckerCheckSimpleTop(x,fp.AccessRes(),sourceoption.None[PType]()){return false}
        if !sourceTypeCheckerQuantifierTerms(x,q)||!sourceTypeCheckerQuantifierSubs(q){return false}
        q.SetTyp(TypeHelper.Bool())
        x.curMember=old;return true
    }
    old:=x.curMember;x.curMember=q
    vars,known:=sourcePQuantifierVars(q);if !known{return false}
    if !sourcewriterlist.Forall(vars,func(v *PLogicalVarDecl)bool{return sourceTypeCheckerCheckType(x,v.Typ())}){return false}
    var expected PType
    if _,ok:=q.(*PForall);ok{expected=TypeHelper.Impure()}else{expected=TypeHelper.Bool()}
    if !sourceTypeCheckerCheckExpr(x,q.Body(),expected){return false}
    if !sourceTypeCheckerQuantifierTerms(x,q)||!sourceTypeCheckerQuantifierSubs(q){return false}
    q.SetTyp(q.Body().Typ())
    x.curMember=old;return true
}
func sourceParserBinderForce(q PQuantifier,s PTypeSubstitution)bool{
    // PBinder original fresh List(ts) before typ substitution,
    // then independent original body.forceSubstitution.
    if !sourceParserBinderSetSubs(q,sourcewriterlist.Literal(s)){return false}
    typ,known:=sourceParserSelectedSubstitute(q.Typ(),s);if !known{return false}
    q.SetTyp(typ)
    return sourceSimpleExpressionForce(q.Body(),s)
}
