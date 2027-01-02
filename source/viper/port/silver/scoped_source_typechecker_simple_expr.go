// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala513–583/585–651/800–814/853 selected literal,
// identifier and annotated expression checking using actual source
// singleton substitution lists and empty-substitution type law.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourceTypeCheckerIssueSimpleError(x *TypeChecker,e PExp,n PNode,label func()(string,bool))bool{
    // Original issueError(n,m:String) evaluates eager label at
    // call argument before entering and demanding messages left.
    text,k:=label();if !k{return false}
    if !sourceTypeCheckerRecord(x,n,func()(string,bool){return text,true}){return false}
    // Original setErrorType after message append, fresh PUnknown.
    e.SetTyp(NewPUnknown())
    return true
}
func sourceTypeCheckerCheckSimpleInternal(x *TypeChecker,e PExp)bool{
    if _,k:=sourceTypeCheckerFields(x);!k||!sourcePNodeOwned(e){return false}
    // Original local extraReturnTypeConstraint=None before match.
    extraReturnTypeConstraint:=sourceoption.None[PType]()
    switch p:=e.(type){
    case *PPredicateInstance:
        result,known:=sourceTypeCheckerPredicateInstance(x,p);if !known||!result.Known(){return false}
        messages:=sourcewriterlist.Nil[string]()
        if result.IsDefined(){messages=result.Get()}
        return sourcewriterlist.Forall(messages,func(message string)bool{return sourceTypeCheckerRecord(x,p,func()(string,bool){return message,true})})
    case *PAnnotatedExp:
        if !sourceTypeCheckerCheckSimpleInternal(x,p.E()){return false}
        e.SetTyp(p.E().Typ());return true
    case PSimpleLiteral:
        if _,k:=sourceLiteralSubstitutions(e);!k{return false}
        if r,ok:=p.(*PResultLit);ok{
            if x.resultAllowed{
                if !sourcePNodeOwned(x.curFunction){return false}
                ft:=x.curFunction.Typ()
                f,ok:=ft.(*PFunctionType);if !ok{return false}
                if _,k:=sourceParsedFunctionTypeFields(f);!k{return false}
                e.SetTyp(f.ResultType())
            }else{
                return sourceTypeCheckerIssueSimpleError(x,e,r,func()(string,bool){return "`result` can only be used in function postconditions",true})
            }
        }
        return true
    case POpApp:
        return sourceTypeCheckerCheckScalarOp(x,p,extraReturnTypeConstraint)
    case *PIdnUseExp:
        ref:=p.Idnref()
        ds,k:=sourceIdnUseDecls(ref);if !k{return false}
        if ds.IsEmpty(){
            return sourceTypeCheckerIssueSimpleError(x,e,p,func()(string,bool){return "undeclared identifier `"+ref.Name()+"`",true})
        }
        first,k:=sourcePIdnUseExpDecl(p);if !k{return false}
        if first.IsEmpty(){
            return sourceTypeCheckerIssueSimpleError(x,e,p,func()(string,bool){return "ambiguous identifier `"+ref.Name()+"`",true})
        }
        // Original independent repeated idnref.decl.get.typ.
        actual,k:=sourcePIdnUseExpDecl(p);if !k{return false}
        p.SetTyp(actual.Get().Typ());return true
    case *PVersionedIdnUseExp:
        ds,k:=sourceIdnUseDecls(p);if !k{return false}
        if ds.IsEmpty(){return sourceTypeCheckerIssueSimpleError(x,e,p,func()(string,bool){return "undeclared identifier `"+p.Name()+"`",true})}
        first,k:=sourceIdnUseDecl(p);if !k{return false}
        if first.IsEmpty(){return sourceTypeCheckerIssueSimpleError(x,e,p,func()(string,bool){return "ambiguous identifier `"+p.Name()+"`",true})}
        actual,k:=sourceIdnUseDecl(p);if !k{return false}
        typed,k:=sourceoption.NarrowView[PDeclarationInner,PTypedVarDecl](actual);if !k{return false}
        p.SetTyp(typed.Get().Typ());return true
    case *PLet:
        return sourceTypeCheckerCheckLet(x,p)
    case PQuantifier:
        return sourceTypeCheckerCheckQuantifier(x,p)
    case *PNewExp:
        if _,k:=sourcePNewExpFields(p);!k{return false}
        return sourceTypeCheckerIssueSimpleError(x,e,p,func()(string,bool){return "unexpected use of `new` as an expression",true})
    default:return false
    }
}
func sourceSimpleExpressionSubstitutions(e PExp)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    if !sourcePNodeOwned(e){return no,false}
    if a,ok:=e.(*PAnnotatedExp);ok{
        // Original def delegates the child collection itself.
        return sourceSimpleExpressionSubstitutions(a.E())
    }
    if p,ok:=e.(*PLet);ok{return sourcePLetSubstitutions(p)}
    if q,ok:=e.(PQuantifier);ok{return sourceParserBinderSubs(q)}
    return sourceLiteralSubstitutions(e)
}
func sourceSimpleExpressionForce(e PExp,s PTypeSubstitution)bool{
    if !sourcePNodeOwned(e){return false}
    switch x:=e.(type){
    case *PAnnotatedExp:return sourceSimpleExpressionForce(x.E(),s)
    case *PLet:return sourcePLetForce(x,s)
    case *PPredicateInstance:return sourcePredicateInstanceForce(x,s)
    case PQuantifier:return sourceParserBinderForce(x,s)
    case POpApp:return sourceParserOpForce(x,s)
    case PSimpleLiteral:return true // original exact empty forceSubstitution
    case *PNewExp:return true
    case *PIdnUseExp:
        t,k:=sourceParserSelectedSubstitute(x.Typ(),s);if !k{return false}
        x.SetTyp(t)
        ground,k:=sourceParserSelectedGround(x.Typ());if !k{return false}
        rt.Assert(ground,nil)
        return true
    case *PVersionedIdnUseExp:
        t,k:=sourceParserSelectedSubstitute(x.Typ(),s);if !k{return false}
        x.SetTyp(t)
        ground,k:=sourceParserSelectedGround(x.Typ());if !k{return false}
        rt.Assert(ground,nil)
        return true
    default:return false
    }
}
func sourceTypeCheckerGroundEmpty(s PTypeSubstitution)(PTypeSubstitution,bool){
    v,ok:=s.(*PTypeSubstitutionImpl);if !ok{return nil,false}
    if _,k:=sourceEmptyTypeSubstitutionFields(&v.PTypeSubstitutionBase);!k{return nil,false}
    // Original pts.m.flatMap over selected Map0 yields generic
    // immutable Iterable List Nil; foldLeft(pts) no callbacks.
    flat:=sourcewriterlist.Nil[string]()
    if !flat.IsEmpty(){return nil,false}
    return s,true
}
func sourceTypeCheckerSelectedSubtype(sub,sup PType)(bool,bool){
    common,known:=sourceParserSelectedCommon(sub,sup,true);if !known{return false,false}
    if common.IsEmpty(){return false,true}
    return sourceParserSelectedTypeEqual(common.Get(),sup)
}
func sourceTypeCheckerSelectAndGround(x *TypeChecker,e PExp,subs sourceParserSubSeq)(PTypeSubstitution,bool){
    // Original require nonempty before actual head.
    if !subs.known()||subs.empty(){return nil,false}
    first,known:=subs.head();if !known{return nil,false}
    return sourceTypeCheckerGroundSelected(x,e,first)
}
func sourceTypeCheckerCheckSimpleTop(x *TypeChecker,e PExp,expected sourceoption.Option[PType])bool{
    if !expected.Known()||!sourceTypeCheckerCheckSimpleInternal(x,e){return false}
    valid,k:=sourceParserSubLeafValid(e.Typ());if !k{return false}
    if !valid{return true}
    subs,k:=sourceParserExpressionSubSeq(e);if !k{return false}
    if subs.empty(){return true}
    // Actual original guarded expected match then independent
    // repeated getter. Preserve abstract collection.Seq receiver.
    expectedValid:=false
    var expectedValue PType
    if !expected.IsEmpty(){expectedValue=expected.Get();expectedValid,k=sourceParserSubLeafValid(expectedValue);if !k{return false}}
    selected,k:=sourceParserExpressionSubSeq(e);if !k{return false}
    if expectedValid{
        expType:=expectedValue
        selected,k=selected.flatMapOption(func(s PTypeSubstitution)(sourceoption.Option[PTypeSubstitution],bool){
            result,known:=sourceParserSubstitutionAddSelected(s,e.Typ(),expType);if !known{return sourceoption.None[PTypeSubstitution](),false}
            return result.toOption()
        });if !k{return false}
    }
    failed:=true
    if !selected.empty(){
        s,k:=sourceTypeCheckerSelectAndGround(x,e,selected);if !k{return false}
        if !sourceSimpleExpressionForce(e,s){return false}
        failed=false
        if !expected.IsEmpty(){
            ok,k:=sourceTypeCheckerSelectedSubtype(e.Typ(),expected.Get());if !k{return false}
            failed=!ok
        }
    }
    if !failed{return true}
    if expected.IsEmpty(){
        return sourceTypeCheckerRecord(x,e,func()(string,bool){return "type error",true})
    }
    actualExpected:=expected.Get()
    // Original isGround receiver before independent exp.typ;
    // on free type, actual exp.typ receiver before separate
    // substitution selection/ground and final substitute.
    ground,k:=sourceParserSelectedGround(e.Typ());if !k{return false}
    reportedActual:=e.Typ()
    if !ground{
        all,k:=sourceParserExpressionSubSeq(e);if !k{return false}
        subst,k:=sourceTypeCheckerSelectAndGround(x,e,all);if !k{return false}
        reportedActual,k=sourceParserSelectedSubstitute(reportedActual,subst);if !k{return false}
    }
    // Existing native parser Pretty backing remains held.
    return sourceTypeCheckerRecord(x,e,func()(string,bool){
        actual:=reportedActual.Pretty(rt.EmptyPF[PNode,string]())
        wanted:=actualExpected.Pretty(rt.EmptyPF[PNode,string]())
        return "found incompatible type `"+actual+"`, expected `"+wanted+"`",true
    })
}
func sourceTypeCheckerCheckSimpleExpr(x *TypeChecker,e PExp,expected PType)bool{
    if d,ok:=e.(PDecreasesClause);ok{
        result,known:=sourceTypeCheckerPDecreases(x,d,expected);if !known||!result.Known()||result.IsDefined(){return false}
        // Original getOrElse(Nil) then foreach: canonical empty List,
        // no issueError callback. Other PExtender cases remain held.
        errors:=sourcewriterlist.Nil[string]()
        return errors.IsEmpty()
    }
    if !sourcePNodeOwned(expected){return false}
    // Selected non-extension original check(exp,expected) calls
    // checkTopTyped with actual fresh Some(expected).
    return sourceTypeCheckerCheckSimpleTop(x,e,sourceoption.Some(expected))
}
