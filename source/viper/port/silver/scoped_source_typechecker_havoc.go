// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Resolver262–270/346–363 actual selected Havoc checker.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceTypeCheckerHavoc(x *TypeChecker,s PStmt,lhs sourceoption.Option[PExp],rhs PExp)bool{
 if lhs.IsDefined()&&!sourceTypeCheckerCheckExpr(x,lhs.Get(),TypeHelper.Bool()){return false}
 const message="Havoc statement must take a field access, predicate, or wand"
 switch e:=rhs.(type){
 case *PFieldAccess:return sourceTypeCheckerCheckSimpleTop(x,e,sourceoption.None[PType]())
 case *PCall:
    if !sourceTypeCheckerCheckExpr(x,e,TypeHelper.Impure()){return false}
    predicate,known:=sourceParserCallIsPredicate(e);if !known{return false}
    if predicate{return true}
    return sourceTypeCheckerRecord(x,s,func()(string,bool){return message,true})
 case *PMagicWandExp:return sourceTypeCheckerCheckExpr(x,e,TypeHelper.Impure())
 default:return sourceTypeCheckerRecord(x,s,func()(string,bool){return message,true})
 }
}
func sourceTypeCheckerHavocStmt(x *TypeChecker,s PStmt)bool{
 o,known:=sourceParserHavocFields(s);if !known{return false}
 // Actual lhs.map occurs inside checkHavoc call, after independent
 // declared types and current-member update in the quantified case.
 check:=func()bool{
    lhs:=sourceoption.None[PExp]()
    if o.lhs.IsDefined(){lhs=sourceoption.Some(o.lhs.Get().lhs)}
    return sourceTypeCheckerHavoc(x,s,lhs,o.rhs)
 }
 if all,ok:=s.(*PQuasihavocall);ok{
    vars,known:=sourcePDelimitedToSeq(o.vars);if !known{return false}
    if !sourcewriterlist.Forall(vars,func(v *PLogicalVarDecl)bool{return sourceTypeCheckerCheckType(x,v.Typ())}){return false}
    return sourceTypeCheckerCheckMember(x,all,check)
 }
 return check()
}
