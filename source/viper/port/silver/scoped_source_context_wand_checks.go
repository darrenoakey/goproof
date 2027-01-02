// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Consistency.scala262–265,429–455/Visitor38–58,161–179.
// Actual selected proof-script shallowCollect and manual wand context.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceContextProofScript(script *Seqn,locals SourceDomainSeq[*LocalVarDecl])(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 type resultOption=sourceoption.Option[*ConsistencyError]
 type liftOption=sourceoption.Option[resultOption]
 lift:=func(n Node)(liftOption,bool){
    absent:=sourceoption.None[resultOption]()
    error:=func(message string,pos Position)liftOption{return sourceoption.Some(sourceoption.Some(NewConsistencyError(message,pos)))}
    switch v:=n.(type){
    case *FieldAssign:return error("Field assignments are not allowed in magic wand proof scripts.",v.Pos()),true
    case *NewStmt:return error("New statements statements are not allowed in magic wand proof scripts.",v.Pos()),true
    case *While:return error("While statements are not allowed in magic wand proof scripts.",v.Pos()),true
    case *LocalVarAssign:
        local,ok:=v.Lhs().(*LocalVar);if !ok{return absent,true}
        name:=local.Name();known:=true
        // Actual locals.exists ordered and short-circuit.
        if !locals.known(){return absent,false}
        pred:=func(d *LocalVarDecl)bool{same,k:=SourceCauseStringEqual(d.Name(),name);known=k;return k&&!same}
        exists:=false
        if locals.list.Known(){exists=!sourcewriterlist.Forall(locals.list,pred)}else{
            for i:=0;i<locals.vector.Len();i++{if !pred(locals.vector.At(i)){exists=true;break}}
        }
        if !known{return absent,false}
        if !exists{return error("Can only assign to local variables that were declared inside the proof script.",v.Pos()),true}
    case *Package:return sourceoption.Some(sourceoption.None[*ConsistencyError]()),true
    }
    return absent,true
 }
 active:=make(map[Node]bool)
 var rec func(Node)(sourcewriterlist.List[resultOption],sourcewritervec.SourceWriterEffectVector[resultOption],bool)
 rec=func(n Node)(sourcewriterlist.List[resultOption],sourcewritervec.SourceWriterEffectVector[resultOption],bool){
    var noL sourcewriterlist.List[resultOption];var noV sourcewritervec.SourceWriterEffectVector[resultOption]
    if !sourcePureFunctionNodeOwned(n)||active[n]{return noL,noV,false}
    active[n]=true;defer delete(active,n)
    // Original PF.lift and Option.fold. Some(None) is a match
    // that stops descent through nested Package, not a no-match.
    matched,known:=lift(n);if !known{return noL,noV,false}
    if matched.IsDefined(){return sourcewriterlist.Cons(matched.Get(),sourcewriterlist.Nil[resultOption]()),noV,true}
    if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){
        terms,k:=sourceGeneratedTriggerTerms(t);if !k{return noL,noV,false}
        r,k:=sourceLegacyVisitorFlatMap(terms,func(e Exp)(SourceDomainSeq[resultOption],bool){l,v,k:=rec(e);return SourceDomainSeq[resultOption]{list:l,vector:v},k})
        return r,noV,k
    }
    if x,ok:=sourceOutlineVisitorMarked(n);ok{
        v,k:=sourceOutlineVisitorFlatMap(x,func(n Node)(SourceDomainSeq[resultOption],bool){l,v,k:=rec(n);return SourceDomainSeq[resultOption]{list:l,vector:v},k})
        return noL,v,k
    }
    children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return noL,noV,false}
    if children.list.Known(){r,known:=sourcewriterlist.FlatMapSeq(children.list,rec);return r,noV,known}
    var values []resultOption
    for i:=0;i<children.vector.Len();i++{
        l,v,known:=rec(children.vector.At(i));if !known||l.Known()==v.Known(){return noL,noV,false}
        if l.Known(){l.Each(func(v resultOption){values=append(values,v)})}else{for j:=0;j<v.Len();j++{values=append(values,v.At(j))}}
    }
    r,known:=sourcewritervec.BuildFrom(children.vector,values);return noL,r,known
 }
 roots:=sourcewriterlist.Literal[Node](script)
 collected,known:=sourcewriterlist.FlatMapSeq(roots,rec);if !known{return no,false}
 // Separate original flatten of inner Some or None only after entire
 // shallowCollect result, including the nested Package stopper.
 return sourcewriterlist.FlatMapOption(collected,func(o resultOption)resultOption{return o})
}
func sourceContextWandRelatedOld(n Node,c *Consistency_Context)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 errors:=sourcewriterlist.Nil[*ConsistencyError]()
 active:=make(map[Node]bool)
 var visit func(Node)bool
 visit=func(n Node)bool{
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false}
    active[n]=true;defer delete(active,n)
    switch x:=n.(type){
    case *MagicWand:
        left,right:=x.Left(),x.Right()
        a,known:=sourceContextWandRelatedOld(left,c.withInsideWandStatus(InsideWandStatusObj.Left()));if !known{return false}
        errors=sourcewriterlist.Concat(errors,a)
        b,known:=sourceContextWandRelatedOld(right,c.withInsideWandStatus(InsideWandStatusObj.Right()));if !known{return false}
        errors=sourcewriterlist.Concat(errors,b)
        return true // original manual visitor does not descend again
    case *LabelledOld:
        guard:=func()(bool,bool){same,known:=SourceCauseStringEqual(x.OldLabel(),LabelledOldObj.LhsOldLabel());return same&&!c.InsideWandStatus().IsRight(),known}
        matched,known:=guard();if !known{return false}
        if matched{
            // Original isDefinedAt followed by actual PF apply guard.
            matched,known=guard();if !known||!matched{return false}
            errors=sourcewriterlist.AppendOne(errors,NewConsistencyError("Wands may use the old[lhs]-expression on the rhs and in their proof script only.",x.Pos()))
            return true
        }
    }
    if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){return sourceLegacyTriggerForeach(t,visit)}
    if x,ok:=sourceOutlineVisitorMarked(n);ok{return sourceOutlineVisitorForeach(x,visit)}
    children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return false}
    if children.list.Known(){return sourcewriterlist.Forall(children.list,visit)}
    for i:=0;i<children.vector.Len();i++{if !visit(children.vector.At(i)){return false}}
    return true
 }
 if !visit(n){return no,false};return errors,true
}
func sourceContextNoGhost(n Node)(bool,bool){
 // Original existsDefined returns immediately on first matching guard.
 found:=false
 known:=sourceProgramPreorder(n,func(v Node)bool{
    switch e:=v.(type){
    case *Unfolding:
        pure,known:=sourceQuantifiedPure(e);if !known{return false};if !pure{found=true;return false}
    case *Applying:
        pure,known:=sourceQuantifiedPure(e);if !known{return false};if !pure{found=true;return false}
    }
    return true
 },make(map[Node]bool))
 if found{return false,true}
 return known,known
}
