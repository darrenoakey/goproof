// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Consistency.scala179–193 original complete args map and Set builder,
// independent three actual Queue iterators/comprehensions.
package silver
import("fmt";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceMethodNoArgsReassigned(args SourceDomainSeq[*LocalVarDecl],root *Seqn)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !args.known(){return no,false}
 vars,k:=sourceLibrarySeqMap(args,func(a *LocalVarDecl)(*LocalVar,bool){if !sourcePureFunctionNodeOwned(a){return nil,false};return a.LocalVar(),true})
 if !k{return no,false}
 ops,k:=scalachamp.NewOps(SourceLocalVarHash,SourceLocalVarEqual,SourceLocalVarSame);if !k{return no,false}
 builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
 if vars.list.Known(){if !sourcewriterlist.Forall(vars.list,builder.Add){return no,false}}else{
    for i:=0;i<vars.vector.Len();i++{if !builder.Add(vars.vector.At(i)){return no,false}}
 }
 argVars:=builder.Result()
 result:=sourcewriterlist.Nil[*ConsistencyError]()
 report:=func(n Stmt,l *LocalVar){result=sourcewriterlist.AppendOne(result,NewConsistencyError(fmt.Sprintf("%s is a reassignment of formal argument %s.",rt.Str(n),rt.Str(l)),n.Pos()))}
 // First original body iterator completely built before comprehension.
 first,k:=sourceProgramIterator(root);if !k{return no,false}
 for{
    n,more,k:=first.next();if !k{return no,false};if !more{break}
    a,ok:=n.(*LocalVarAssign);if !ok{continue}
    l,ok:=a.Lhs().(*LocalVar);if !ok{return no,false}
    found,k:=argVars.Contains(l);if !k{return no,false};if !found{continue}
    target,ok:=a.Lhs().(*LocalVar);if !ok{return no,false};report(a,target)
 }
 // Separate original MethodCall comprehension, nested targets actual
 // source List/Vector withFilter.foreach, not native target slices.
 second,k:=sourceProgramIterator(root);if !k{return no,false}
 for{
    n,more,k:=second.next();if !k{return no,false};if !more{break}
    call,ok:=n.(*MethodCall);if !ok{continue}
    _,targets,k:=sourceProgramMethodActualFields(call);if !k||!targets.known(){return no,false}
    visit:=func(t *LocalVar)bool{found,k:=argVars.Contains(t);if !k{return false};if found{report(call,t)};return true}
    if targets.list.Known(){if !sourcewriterlist.Forall(targets.list,visit){return no,false}}else{
       for i:=0;i<targets.vector.Len();i++{if !visit(targets.vector.At(i)){return no,false}}
    }
 }
 // Third independent NewStmt comprehension and repeated lhs demand.
 third,k:=sourceProgramIterator(root);if !k{return no,false}
 for{
    n,more,k:=third.next();if !k{return no,false};if !more{break}
    stmt,ok:=n.(*NewStmt);if !ok{continue}
    if _,k:=sourceNewStmtListFields(stmt);!k{return no,false}
    l:=stmt.Lhs()
    found,k:=argVars.Contains(l);if !k{return no,false};if !found{continue}
    report(stmt,stmt.Lhs())
 }
 return result,true
}
