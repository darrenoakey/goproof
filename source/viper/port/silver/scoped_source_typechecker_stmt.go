// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala209–277 selected source statement check dispatch.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"

func sourceTypeCheckerCheckStmt(x *TypeChecker,s PStmt)bool{
    if _,known:=sourceTypeCheckerFields(x);!known||!sourcePNodeOwned(s){return false}
    switch stmt:=s.(type){
    case *PRefute:
        result,known:=sourceTypeCheckerPRefute(x,stmt);if !known||!result.Known()||result.IsDefined(){return false}
        return sourcewriterlist.Nil[string]().IsEmpty()
    case *PAnnotatedStmt:
        if !sourcePNodeOwned(stmt.Annotation()){return false}
        return sourceTypeCheckerCheckStmt(x,stmt.Stmt())
    case *PSeqn:
        o,known:=sourcePSeqnFields(stmt);if !known{return false}
        group:=o.group
        return sourceTypeCheckerCheckMember(x,stmt,func()bool{
            ss,known:=sourcePDelimitedToSeq(group.Inner());if !known{return false}
            return sourcewriterlist.Forall(ss,func(v PStmt)bool{return sourceTypeCheckerCheckStmt(x,v)})
        })
    case *PFold:
        e:=stmt.E()
        if !sourceTypeCheckerPredicateAccess(x,e,"abstract predicates cannot be folded"){return false}
        return sourceTypeCheckerCheckExpr(x,e,TypeHelper.Predicate())
    case *PUnfold:
        e:=stmt.E()
        if !sourceTypeCheckerPredicateAccess(x,e,"abstract predicates cannot be unfolded"){return false}
        return sourceTypeCheckerCheckExpr(x,e,TypeHelper.Predicate())
    case *PPackageWand:
        o,known:=sourcePPackageWandFields(stmt);if !known{return false}
        if !sourceTypeCheckerCheckExpr(x,o.expression,TypeHelper.Wand()){return false}
        if !sourceTypeCheckerMagicWand(x,o.expression){return false}
        return o.proof.IsEmpty()||sourceTypeCheckerCheckStmt(x,o.proof.Get())
    case *PApplyWand:
        e:=stmt.E()
        if !sourceTypeCheckerCheckExpr(x,e,TypeHelper.Wand()){return false}
        return sourceTypeCheckerMagicWand(x,e)
    case *PExhale:
        return sourceTypeCheckerCheckExpr(x,stmt.E(),TypeHelper.Impure())
    case *PAssert:
        return sourceTypeCheckerCheckExpr(x,stmt.E(),TypeHelper.Impure())
    case *PInhale:
        return sourceTypeCheckerCheckExpr(x,stmt.E(),TypeHelper.Impure())
    case *PAssume:
        return sourceTypeCheckerCheckExpr(x,stmt.E(),TypeHelper.Impure())
    case *PAssign:
        return sourceTypeCheckerAssign(x,stmt)
    case *PLabel:
        o,known:=sourcePLabelFields(stmt);if !known{return false}
        invs,known:=sourcePDelimitedToSeq(o.invs);if !known{return false}
        return sourcewriterlist.Forall(invs,func(i *PSpecification)bool{
            return sourceTypeCheckerCheckExpr(x,i.E(),TypeHelper.Impure())
        })
    case *PGoto,*PSkip:
        return true
    case *PIf:
        o,known:=sourcePIfFields(stmt);if !known{return false}
        cond,thn,els:=stmt.Cond(),stmt.Thn(),o.els
        if !sourceTypeCheckerCheckExpr(x,cond.Inner(),TypeHelper.Bool()){return false}
        if !sourceTypeCheckerCheckStmt(x,thn){return false}
        return els.IsEmpty()||sourceTypeCheckerCheckStmt(x,els.Get())
    case *PElse:
        return sourceTypeCheckerCheckStmt(x,stmt.Els())
    case *PWhile:
        cond,invs,body:=stmt.Cond(),stmt.Invs(),stmt.Body()
        if !sourceTypeCheckerCheckExpr(x,cond.Inner(),TypeHelper.Bool()){return false}
        specs,known:=sourcePSpecsToSeq(invs);if !known{return false}
        if !sourcewriterlist.Forall(specs,func(inv *PSpecification)bool{
            if !sourceTypeCheckerCheckExpr(x,inv.E(),TypeHelper.Impure()){return false}
            return sourceTypeCheckerNoPerm(x,inv.E(),false)
        }){return false}
        return sourceTypeCheckerCheckStmt(x,body)
    case *PQuasihavoc,*PQuasihavocall:return sourceTypeCheckerHavocStmt(x,s)
    case *PVars:
        o,known:=sourcePVarsFields(stmt);if !known{return false}
        vars,known:=sourcePDelimitedToSeq(o.vars);if !known{return false}
        if !sourcewriterlist.Forall(vars,func(v *PLocalVarDecl)bool{return sourceTypeCheckerCheckType(x,v.Typ())}){return false}
        assign,known:=sourcePVarsAssign(stmt);if !known{return false}
        return assign.IsEmpty()||sourceTypeCheckerAssign(x,assign.Get())
    // Actual optional package/havoc collection owner and extension
    // callback, unexpected-node formatter remain technical.
    default:return false
    }
}
