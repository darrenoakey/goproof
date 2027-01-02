// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala31–276 actual selected rule chain, BottomUp child
// recursion, default fallback, original recursive simplification/cache.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceSimplifierSingle(e Exp,assume bool)(Exp,bool){
 first,known:=sourceReadSimplified(e);if !known{return nil,false}
 if first.IsDefined(){
    // Original separate root.simplified.get after actual guard.
    second,known:=sourceReadSimplified(e);if !known||second.IsEmpty(){return nil,false}
    return second.Get(),true
 }
 // Actual ordered original case regions. No semantic match -> next
 // original region; technical inability never becomes no-match.
 callbacks:=[]func(Exp)(Exp,bool,bool){
    func(e Exp)(Exp,bool,bool){return sourceSimplifierBooleanPrefix(e,assume)},
    func(e Exp)(Exp,bool,bool){return sourceSimplifierConditional(e,assume)},
    sourceSimplifierIntMinus,
    func(e Exp)(Exp,bool,bool){return sourceSimplifierPermission(e,assume)},
    sourceSimplifierIntBinary,
 }
 for _,rule:=range callbacks{
    out,matched,known:=rule(e);if !known{return nil,false};if matched{return out,true}
 }
 // Original applyOrElse default is the same original node.
 return e,true
}
func sourceSimplifierStmtDefined(n Node)(bool,bool){
 if !sourceParsedProductAdmitted(n){return false,false}
 switch x:=n.(type){
 case *Seqn:
    if x.sourceTerminationSeqn!=nil{return sourceMixedSeqnContainsEmpty(x)}
    fields,known:=sourceParsedSeqnFieldsOf(x);if !known{return false,false}
    // Same original first stable identifier pattern mismatch (Seqn vs Seq).
    _=actualSourceParsedEmptyStmt()
    target:=actualSourceParsedEmptyStmt()
    found:=false;valid:=true
    sourcewriterlist.Forall(fields.statements,func(s Stmt)bool{
        same,known:=sourceParsedNodeEqual(s,target);if !known{valid=false;return false};if same{found=true;return false};return true
    })
    return found,valid
 case *If:
    c,t,f:=x.Cond(),x.Thn(),x.Els()
    same,known:=sourceParsedNodeEqual(actualSourceParsedEmptyStmt(),t);if !known{return false,false}
    if same{same,known=sourceParsedNodeEqual(actualSourceParsedEmptyStmt(),f);if !known{return false,false};if same{return true,true}}
    switch c.(type){case *TrueLit,*FalseLit:return true,true}
 }
 return false,true
}
func sourceSimplifierChildren(n Node,next func(Node)(Node,bool))(Node,bool){
 equal:=sourceParsedNodeEqual
 switch x:=n.(type){
 case *Program:return ScopedSourceRewriteProgramChildren(x,next,equal)
 case *Domain:return ScopedSourceRewriteDomainChildren(x,next,equal)
 case *DomainFunc:return sourceRewriteParsedDomainFuncChildren(x,next,equal)
 case *Function:return ScopedSourceRewriteLibraryFunctionChildren(x,next,equal)
 case *Predicate:return sourceRewriteParsedPredicateChildren(x,next,equal)
 case *Method:return sourceRewriteParsedMethodChildren(x,next,equal)
 case *Seqn:if x.sourceTerminationSeqn!=nil{return sourceRewriteMixedSeqnChildren(x,next,equal)};return sourceRewriteParsedSeqnChildren(x,next,equal)
 case *Label:return sourceRewriteParsedLabelChildren(x,next,equal)
 case *NamedDomainAxiom,*AnonymousDomainAxiom,*UnnamedLocalVarDecl,*Assert,*Assume,*Inhale,*Exhale,*Fold,*Unfold,*LocalVarAssign,*FieldAssign,*If,*Goto:
    return sourceRewriteParsedFixedChildren(n,next,equal)
 }
 return sourcePermissionTransformChildren(n,next)
}
func sourceSimplifierVisit(n Node,assume bool,active map[Node]bool)(Node,bool){
 if !sourceParsedProductAdmitted(n)||active[n]{return nil,false}
 active[n]=true;defer delete(active,n)
 var mapped Node
 var known bool
 if e,ok:=n.(Exp);ok{
    cache,known:=sourceReadSimplified(e);if !known{return nil,false}
    if cache.IsDefined(){mapped,known=sourceSimplifierSkipCached(e)}else{
        mapped,known=sourceSimplifierChildren(n,func(child Node)(Node,bool){return sourceSimplifierVisit(child,assume,active)})
    }
    if !known{return nil,false}
 }else{
    mapped,known=sourceSimplifierChildren(n,func(child Node)(Node,bool){return sourceSimplifierVisit(child,assume,active)})
    if !known{return nil,false}
 }
 // Original BottomUp withChildren completed before the rule domain.
 if e,ok:=mapped.(Exp);ok{
    // Original simplifyAndCache isDefinedAt Exp always true.
    rewritten,known:=sourceSimplifierSingle(e,assume);if !known{return nil,false}
    simplified:=rewritten
    if rewritten!=e{
        // Original recursive simplify invocation on changed root,
        // children already cached, independent actual strategy.
        next,known:=sourceSimplifySelected(rewritten,assume);if !known{return nil,false}
        simplified,ok=next.(Exp);if !ok{return nil,false}
    }
    // Original two independently fresh Some assignments, even when
    // simplified is the same reference. Native projection not source.
    if !sourceSetSimplified(e,sourceoption.Some[Exp](simplified)){return nil,false}
    if !sourceSetSimplified(simplified,sourceoption.Some[Exp](simplified)){return nil,false}
    return simplified,true
 }
 defined,known:=sourceSimplifierStmtDefined(mapped);if !known{return nil,false}
 if !defined{return mapped,true}
 rewritten,matched,known:=sourceSimplifierStmt(mapped);if !known||!matched{return nil,false}
 if rewritten==mapped{return mapped,true}
 return sourceSimplifySelected(rewritten,assume)
}
func sourceSimplifySelected(n Node,assume bool)(Node,bool){
 result,known:=sourceSimplifierVisit(n,assume,make(map[Node]bool));if !known{return nil,false}
 // Original Strategy.selectStrat only changed whole root properties.
 if result!=n{result.InitProperties()}
 return result,true
}
func sourceAssumeSimplifier(e Exp)(Exp,bool){
 result,known:=sourceSimplifySelected(e,false);if !known{return nil,false}
 out,ok:=result.(Exp);return out,ok
}
