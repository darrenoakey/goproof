// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Actual Statement.scala154–160 primary Seqn fields (not Nodes).
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTransitiveSeqnSlots(x *Seqn)([]sourceTransitiveSlot,bool){
 if x==nil||x.Self()!=x{return nil,false}
 if x.sourceTerminationSeqn!=nil{
    o,k:=sourceTerminationSeqnFields(x);if !k{return nil,false};f:=o.fields
    var decls SourceDomainSeq[*LocalVarDecl]
    if f.declarations.list.Known(){v,k:=sourcewriterlist.NarrowView[Declaration,*LocalVarDecl](f.declarations.list);if !k{return nil,false};decls=SourceDomainSeqList(v)}else{v,k:=sourcewritervec.NarrowView[Declaration,*LocalVarDecl](f.declarations.vector);if !k{return nil,false};decls=SourceDomainSeqVector(v)}
    return []sourceTransitiveSlot{sourceTransitiveSeq(func()SourceDomainSeq[Stmt]{return f.statements}),sourceTransitiveSeq(func()SourceDomainSeq[*LocalVarDecl]{return decls})},true
 }
 if x.sourceOutlineVectors!=nil{
    o,k:=sourceTransitiveOutlineLegacyFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{
       sourceTransitiveOutlineLegacyVector(len(o.statements.values),func(i int)(Node,bool){n:=o.statements.values[i];return n,sourcePureFunctionNodeOwned(n)}),
       sourceTransitiveOutlineLegacyVector(len(o.declarations.values),func(i int)(Node,bool){n,k:=o.declarations.values[i].(Node);return n,k&&sourcePureFunctionNodeOwned(n)})},true
 }
 if x.sourceDefaultMethodSeqn!=nil{
    o:=x.sourceDefaultMethodSeqn
    switch o.site{
    case scopedSourceDefaultMethodInit:if !ScopedSourceDefaultMethodInitAdmitted(x){return nil,false}
    case scopedSourceDefaultMethodBody:if !ScopedSourceDefaultMethodBodyAdmitted(x){return nil,false}
    case scopedSourceDefaultMethodAssumeFalse:if !scopedSourceMethodAssumeFalseBodyAdmitted(x){return nil,false}
    default:return nil,false
    }
    // The original declaration slot is a retained Vector0, not Nil.
    d,k:=sourcewritervec.NarrowView[Declaration,*LocalVarDecl](o.declarations);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Stmt]{return o.statements}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return d})},true
 }
 if ScopedSourceOutlineGeneratedLowerMarked(x){
    s,d,k:=ScopedSourceOutlineGeneratedLowerFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Stmt]{return s}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return d})},true
 }
 if ScopedSourceMethodBackAssignmentsMarked(x){
    s,k:=ScopedSourceMethodBackAssignments(x);if !k{return nil,false}
    // Original explicit Seq() immutable Nil declaration field.
    return []sourceTransitiveSlot{sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Stmt]{return s}),sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return sourcewriterlist.Nil[*LocalVarDecl]()})},true
 }
 f,k:=sourceParsedSeqnFieldsOf(x);if !k{return nil,false}
 decls,k:=sourcewriterlist.NarrowView[Declaration,*LocalVarDecl](f.declarations);if !k{return nil,false}
 return []sourceTransitiveSlot{sourceTransitiveList(func()sourcewriterlist.List[Stmt]{return f.statements}),sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return decls})},true
}
