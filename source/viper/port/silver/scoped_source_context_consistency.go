// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Consistency.scala369–427 and Visitor.scala30–41
// selected actual context-dependent consistency driver.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceContextDependentConsistency(n Node,p *Program)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{return no,false}
 initial:=NewConsistency_Context(p,InsideWandStatusObj.No(),false)
 errors:=sourcewriterlist.Nil[*ConsistencyError]()
 active:=make(map[Node]bool)
 appendError:=func(msg string,pos Position){errors=sourcewriterlist.AppendOne(errors,NewConsistencyError(msg,pos))}
 rule:=func(c *Consistency_Context)func(Node)(*Consistency_Context,bool){
    return func(n Node)(*Consistency_Context,bool){
        switch x:=n.(type){
        case *Package:
            script:=x.ProofScript()
            // Original locals.map class pattern complete before proof check.
            callback:=func(d Declaration)(*LocalVarDecl,bool){v,ok:=d.(*LocalVarDecl);return v,ok&&sourcePureFunctionNodeOwned(v)}
            var locals SourceDomainSeq[*LocalVarDecl]
            if sourceGeneratedSeqnScopeMarked(script){
                _,decls,known:=sourceGeneratedSeqnScopeFields(script);if !known{return nil,false}
                if decls.list.Known(){l,k:=sourcewriterlist.MapQualified(decls.list,callback);if !k{return nil,false};locals=SourceDomainSeqList(l)}else{v,k:=sourcewritervec.Map(decls.vector,callback);if !k{return nil,false};locals=SourceDomainSeqVector(v)}
            }else{
                fields,known:=sourceParsedSeqnFieldsOf(script);if !known{return nil,false}
                l,k:=sourcewriterlist.MapQualified(fields.declarations,callback);if !k{return nil,false};locals=SourceDomainSeqList(l)
            }
            rest,known:=sourceContextProofScript(script,locals);if !known{return nil,false}
            errors=sourcewriterlist.Concat(errors,rest)
            return c.withInsideWandStatus(InsideWandStatusObj.Yes()),true
        case *MagicWand:
            lhs,rhs:=x.Left(),x.Right()
            left,known:=sourceContextWandRelatedOld(lhs,c.withInsideWandStatus(InsideWandStatusObj.Left()));if !known{return nil,false}
            errors=sourcewriterlist.Concat(errors,left)
            right,known:=sourceContextWandRelatedOld(rhs,c.withInsideWandStatus(InsideWandStatusObj.Right()));if !known{return nil,false}
            errors=sourcewriterlist.Concat(errors,right)
            clean,known:=sourceContextNoGhost(x);if !known{return nil,false}
            if !clean{appendError("Ghost operations may not occur inside of wands.",x.Pos())}
            return c.withInsideWandStatus(InsideWandStatusObj.Yes()),true
        case *LabelledOld:
            guard:=func()(bool,bool){same,known:=SourceCauseStringEqual(x.OldLabel(),LabelledOldObj.LhsOldLabel());if !known{return false,false};return same&&!c.InsideWandStatus().IsInside(),true}
            matched,known:=guard();if !known{return nil,false}
            if matched{matched,known=guard();if !known||!matched{return nil,false};appendError("Labelled old expressions with \"lhs\" label may only occur inside wands and their proof scripts.",x.Pos())}
            return c,true
        case *FieldAccessPredicate,*PredicateAccessPredicate:
            if _,known:=ScopedSourceAccessPermissionOption(n.(AccessPredicate));!known{return nil,false}
            return NewConsistency_Context(c.Program(),c.InsideWandStatus(),true),true
        case *WildcardPerm:
            if !c.InsideAccessPredicateStatus(){
                if c.InsideAccessPredicateStatus(){return nil,false}
                appendError("\"wildcard\" can only be used in accessibility predicates",x.Pos())
            }
            return c,true
        case *DomainType:
            tag,known:=SourceMeasureTypeTag(x);if !known||tag!="DomainType"||!(ScopedSourceDomainTypeMarked(x)||ScopedSourceEmptyDomainTypeMarked(x)||ScopedSourceVectorDomainTypeMarked(x)||ScopedSourceListDomainTypeMarked(x)){return nil,false}
            prog:=c.Program();name:=x.DomainName();prog.DomainsByName()
            found:=sourceProgramNameGet(&prog.sourceProgram.domainsNames,name)
            if found.IsEmpty(){appendError(fmt.Sprintf("DomainType references non-existent domain %s.",x.DomainName()),NoPosition);return c,true}
            _,interpretation,known:=scopedSourceDomainFields(found.Get());if !known{return nil,false}
            if interpretation.IsDefined(){appendError(fmt.Sprintf("DomainType %s references domain with interpretation; must use BackendType instead.",x.DomainName()),NoPosition)}
            return c,true
        case *BackendType:
            if !sourceBackendTypeKnown(x){return nil,false}
            prog:=c.Program();name:=x.ViperName();prog.DomainsByName()
            found:=sourceProgramNameGet(&prog.sourceProgram.domainsNames,name)
            if found.IsEmpty(){appendError(fmt.Sprintf("BackendType references non-existent domain %s.",x.ViperName()),NoPosition);return c,true}
            domain:=found.Get()
            _,interpretation,known:=scopedSourceDomainFields(domain);if !known{return nil,false}
            if interpretation.IsEmpty(){appendError(fmt.Sprintf("BackendType %s references domain without interpretation; must use DomainType instead.",x.ViperName()),NoPosition);return c,true}
            // Independent original second guard's domain.interpretations.get.
            _,again,known:=scopedSourceDomainFields(domain);if !known||again.IsEmpty(){return nil,false}
            same,known:=sourceInterpretationMapEqual(again.Get(),x.sourceBackendType.interpretations);if !known{return nil,false}
            if !same{appendError(fmt.Sprintf("BackendType %s has different interpretations than the domain it references.",x.ViperName()),NoPosition)}
            return c,true
        default:return c,true
        }
    }
 }
 var visit func(Node,*Consistency_Context)bool
 visit=func(n Node,c *Consistency_Context)bool{
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false};active[n]=true;defer delete(active,n)
    // Original f(c) per node and sibling-independent resulting Context.
    fWithContext:=rule(c)
    next,known:=fWithContext(n);if !known{return false}
    if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){return sourceLegacyTriggerForeach(t,func(v Node)bool{return visit(v,next)})}
    if x,ok:=sourceOutlineVisitorMarked(n);ok{return sourceOutlineVisitorForeach(x,func(v Node)bool{return visit(v,next)})}
    children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return false}
    if children.list.Known(){return sourcewriterlist.Forall(children.list,func(v Node)bool{return visit(v,next)})}
    for i:=0;i<children.vector.Len();i++{if !visit(children.vector.At(i),next){return false}}
    return true
 }
 if !visit(n,initial){return no,false};return errors,true
}
