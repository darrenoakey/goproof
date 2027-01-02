// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala323–343 actual source assignment callback,
// independent temporary Option flatten and duplicate Field check,
// selected no-dependency-info original final Seqn.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceMethodCallFieldsDistinct(fields sourcewriterlist.List[*Field])(bool,bool){
    ops,k:=scalachamp.NewOps(
        func(f *Field)(uint32,bool){return SourceFieldProductHash(f,SourceTypeHash)},
        func(a,b *Field)(bool,bool){return SourceFieldProductEqual(a,b,SourceTypeEqual)},
        func(a,b *Field)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)},
    );if !k{return false,false}
    seen,k:=scalachamp.NewSourceDistinctSet(ops);if !k{return false,false}
    distinct,k:=sourcewriterlist.DistinctQualified(fields,seen.Add);if !k{return false,false}
    // Actual distinct.size before independent original xs.size.
    return distinct.Len()==fields.Len(),true
}
func sourceMethodCallDuplicateMessage(errorNode PNode)bool{
    // Original Consistency.messages ++= FastMessaging.message(...).
    old:=Consistency.sourceMessages
    if !sourceProgramListMatches(old,Consistency.messages)||!sourcePNodeOwned(errorNode){return false}
    actualPos,known:=sourcePNodeErrorPosition(errorNode);if !known{return false}
    pos,ok:=actualPos.(*SourcePosition);if !ok||pos==nil{return false}
    // Original default cond=true and error=true, actual FastMessage
    // followed by IndexedSeq single result before List ++.
    msg:=NewFastMessage("multiple targets which access the same field are not allowed",pos,true)
    v,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*FastMessage](),[]*FastMessage{msg});if !k{return false}
    Consistency.sourceMessages=sourcewriterlist.AppendVector(old,v)
    Consistency.messages=Consistency.sourceMessages.Values()
    return true
}
func(x *Translator)sourceMethodCallAssign(errorNode PNode,targets sourcewriterlist.List[PAssignTarget],assign func(sourcewriterlist.List[*LocalVar])(Stmt,bool))(Stmt,bool){
    ts,k:=x.sourceMethodCallAssignPrefix(targets);if !k||assign==nil{return nil,false}
    // Original complete ts.map(_._2) before actual assignment callback.
    mappedTargets:=sourcewriterlist.Map(ts,func(t *sourceMethodCallTargetPair)*LocalVar{return t.target})
    assn,k:=assign(mappedTargets);if !k||!sourcePureFunctionNodeOwned(assn){return nil,false}
    // Independent original ts.flatMap(_._1), not accumulated earlier.
    tmps,k:=sourcewriterlist.FlatMapOption(ts,func(t *sourceMethodCallTargetPair)sourceoption.Option[*sourceMethodCallTemps]{return t.temporary})
    if !k{return nil,false}
    if tmps.IsEmpty(){return assn,true}
    fields,k:=sourcewriterlist.MapQualified(tmps,func(t *sourceMethodCallTemps)(*Field,bool){
        f,ok:=t.fieldAssign.Lhs().(*FieldAccess);if !ok{return nil,false}
        return f.Field(),true
    });if !k{return nil,false}
    distinct,k:=sourceMethodCallFieldsDistinct(fields);if !k{return nil,false}
    if !distinct&&!sourceMethodCallDuplicateMessage(errorNode){return nil,false}
    // Original dependency info conditional only after duplicate message.
    // Broader source DependencyTypeInfo and transformation callbacks held.
    if x.attachDependencyAnalysisInfo{return nil,false}
    var dependencyInfo Info=NoInfo
    // Even identity withDependencyAnalysisInfo is independently invoked
    // by each original strict map, with the false source mode.
    withInfo:=func(s Stmt)(Stmt,bool){
        if x.attachDependencyAnalysisInfo{return nil,false}
        return s,true
    }
    before,k:=sourcewriterlist.MapQualified(tmps,func(t *sourceMethodCallTemps)(Stmt,bool){return withInfo(t.receiverInit)});if !k{return nil,false}
    statements:=sourcewriterlist.Concat(before,sourcewriterlist.Literal[Stmt](assn))
    after,k:=sourcewriterlist.MapQualified(tmps,func(t *sourceMethodCallTemps)(Stmt,bool){return withInfo(t.fieldAssign)});if !k{return nil,false}
    statements=sourcewriterlist.Concat(statements,after)
    declarationPairs,k:=sourcewriterlist.FlatMapSeq(tmps,func(t *sourceMethodCallTemps)(sourcewriterlist.List[*LocalVarDecl],sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],bool){
        return sourcewriterlist.Literal(t.receiverDecl,t.targetDecl),sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{},true
    });if !k{return nil,false}
    declarations,k:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](declarationPairs);if !k{return nil,false}
    pos:=assn.Pos()
    info:=sourceAnnotationMakePair(assn.Info(),dependencyInfo)
    return newSourceParsedSeqn(sourceParsedSeqnFields{statements:statements,declarations:declarations},pos,info,NoTrafos)
}
