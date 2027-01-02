// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Ast.scala215–221 selected actual first-list product iterator
// slots, not Nodes.subnodes or typed suffix.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
type sourceTransitiveRec func(Node)(SourceDomainSeq[*ConsistencyError],bool)
type sourceTransitiveSlot func(sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool)
func sourceTransitiveNil()SourceDomainSeq[*ConsistencyError]{return SourceDomainSeqList(sourcewriterlist.Nil[*ConsistencyError]())}
func sourceTransitiveScalar(read func())sourceTransitiveSlot{
 return func(sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){read();return sourceTransitiveNil(),true}
}
func sourceTransitiveNode[A Node](read func()A)sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){return rec(read())}
}
func sourceTransitiveList[A Node](read func()sourcewriterlist.List[A])sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){
    // Actual immutable List.flatMap fully completes for this product
    // slot, before parent flatMapped iterator yields any of its result.
    result,k:=sourcewriterlist.FlatMapSeq(read(),func(n A)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
       v,k:=rec(n);return v.list,v.vector,k&&v.known()
    });return SourceDomainSeqList(result),k
 }
}
func sourceTransitiveVector[A Node](read func()sourcewritervec.SourceWriterEffectVector[A])sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){
    var no SourceDomainSeq[*ConsistencyError]
    receiver:=read();if !receiver.Known(){return no,false}
    // Original strict Vector.flatMap builder: every completed child
    // result is traversed and added before the next callback.
    var values []*ConsistencyError
    for i:=0;i<receiver.Len();i++{
        v,k:=rec(receiver.At(i));if !k||!v.known(){return no,false}
        if v.list.Known(){v.list.Each(func(e *ConsistencyError){values=append(values,e)})}else{
            for j:=0;j<v.vector.Len();j++{values=append(values,v.vector.At(j))}
        }
    }
    out,k:=sourcewritervec.BuildFrom(receiver,values);return SourceDomainSeqVector(out),k
 }
}
func sourceTransitiveSeq[A Node](read func()SourceDomainSeq[A])sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){
    v:=read();if !v.known(){return SourceDomainSeq[*ConsistencyError]{},false}
    if v.list.Known(){return sourceTransitiveList(func()sourcewriterlist.List[A]{return v.list})(rec)}
    return sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[A]{return v.vector})(rec)
 }
}
// The actual selected legacy immutable List retains its own cons cells.
func sourceTransitiveLegacyList[A Node](read func()*scopedSourceTriggerList[A])sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){
    remaining:=read()
    inner:=sourceTransitiveNil()
    index:=0
    next:=func()(*ConsistencyError,bool,bool){
       for{
          if inner.list.Known(){
             if !inner.list.IsEmpty(){e:=sourcewriterlist.Head(inner.list);inner.list=sourcewriterlist.DropOne(inner.list);return e,true,true}
          }else if index<inner.vector.Len(){e:=inner.vector.At(index);index++;return e,true,true}
          if remaining==nil{return nil,false,true}
          v,k:=rec(remaining.head);if !k||!v.known(){return nil,false,false}
          inner=v;index=0;remaining=remaining.tail
       }
    }
    // Strict List.flatMap: consume each completed child result into
    // the private fresh List builder before demanding the next head.
    result,k:=sourcewriterlist.FromIteratorQualified(next);return SourceDomainSeqList(result),k
 }
}
func sourceTransitiveOption[A Node](read func()sourceoption.Option[A])sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){
    v:=read();if !v.Known(){return SourceDomainSeq[*ConsistencyError]{},false}
    if v.IsEmpty(){return sourceTransitiveNil(),true}
    return rec(v.Get())
 }
}
func sourceTransitiveSlots(n Node)([]sourceTransitiveSlot,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 switch x:=n.(type){
 case *Program:
    f,k:=ScopedSourceProgramFieldsOf(x);if !k{return nil,false}
    return []sourceTransitiveSlot{
       sourceTransitiveList(func()sourcewriterlist.List[*Domain]{return f.Domains}),
       sourceTransitiveList(func()sourcewriterlist.List[*Field]{return f.Fields}),
       sourceTransitiveList(func()sourcewriterlist.List[*Function]{return f.Functions}),
       sourceTransitiveList(func()sourcewriterlist.List[*Predicate]{return f.Predicates}),
       sourceTransitiveList(func()sourcewriterlist.List[*Method]{return f.Methods}),
       sourceTransitiveList(func()sourcewriterlist.List[ExtensionMember]{return f.Extensions}),
    },true
 case *Domain:
    f,opt,k:=scopedSourceDomainFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
       sourceTransitiveSeq(func()SourceDomainSeq[*DomainFunc]{return f.Functions}),
       sourceTransitiveSeq(func()SourceDomainSeq[DomainAxiom]{return f.Axioms}),
       sourceTransitiveSeq(func()SourceDomainSeq[*TypeVar]{return f.TypVars}),
       sourceTransitiveScalar(func(){_=opt})},true
 case *DomainFunc:
    if !scopedSourceDomainFuncKnown(x){return nil,false};o:=x.sourceDomainFunc
    var args sourceTransitiveSlot
    if o.parsed{args=sourceTransitiveList(func()sourcewriterlist.List[sourceParsedDomainFuncArg]{return o.parsedArgs})}else if !o.vector{args=sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return o.listArgs})}else{args=sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return o.arguments})}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),args,sourceTransitiveNode(x.Typ),sourceTransitiveScalar(func(){_=o.unique}),sourceTransitiveScalar(func(){_=o.interpretation})},true
 case *Function:
    if ScopedSourceGlobalFunctionMarked(x){
       o,k:=scopedSourceGlobalFunctionFields(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),
          sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return o.args}),
          sourceTransitiveNode(x.Typ),
          sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.pres}),
          sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.posts}),
          sourceTransitiveOption(func()sourceoption.Option[Exp]{return o.body})},true
    }
    if ScopedSourcePureFunctionMarked(x){
       f,k:=ScopedSourcePureFunctionFieldsOf(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return f.Args}),
          sourceTransitiveNode(x.Typ),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return f.Pres}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return f.Posts}),
          sourceTransitiveOption(func()sourceoption.Option[Exp]{return f.Body})},true
    }
    f,k:=ScopedSourceLibraryFunctionFieldsOf(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
       sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return f.Args}),
       sourceTransitiveNode(x.Typ),
       sourceTransitiveList(func()sourcewriterlist.List[Exp]{return f.Pres}),
       sourceTransitiveList(func()sourcewriterlist.List[Exp]{return f.Posts}),
       sourceTransitiveOption(func()sourceoption.Option[Exp]{return f.Body})},true
 case *Predicate:
    if ScopedSourcePredicateMarked(x){
       f,k:=ScopedSourcePredicateFieldsOf(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return f.Args}),
          sourceTransitiveOption(func()sourceoption.Option[Exp]{return f.Body})},true
    }
    o,k:=sourceParsedPredicateFields(x);if !k||o.partial{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
       sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return o.args}),
       sourceTransitiveOption(func()sourceoption.Option[Exp]{return o.body})},true
 case *Method:
    if x.sourceTerminationMethod!=nil{
       o,k:=sourceTerminationMethodFields(x);if !k{return nil,false};f:=o.fields
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
           sourceTransitiveSeq(func()SourceDomainSeq[*LocalVarDecl]{return f.args}),
           sourceTransitiveSeq(func()SourceDomainSeq[*LocalVarDecl]{return f.returns}),
           sourceTransitiveSeq(func()SourceDomainSeq[Exp]{return f.pres}),
           sourceTransitiveSeq(func()SourceDomainSeq[Exp]{return f.posts}),
           sourceTransitiveOption(func()sourceoption.Option[*Seqn]{return f.body})},true
    }
    if ScopedSourceDefaultMethodMarked(x){
       f,k:=ScopedSourceDefaultMethodFieldsOf(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return f.Args}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return f.Returns}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return f.Pres}),
          sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return f.Posts}),
          sourceTransitiveOption(func()sourceoption.Option[*Seqn]{return f.Body})},true
    }
    if ScopedSourceLibraryMethodMarked(x){
       f,k:=ScopedSourceLibraryMethodFieldsOf(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
          sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return f.Args}),
          sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return f.Returns}),
          sourceTransitiveList(func()sourcewriterlist.List[Exp]{return f.Pres}),
          sourceTransitiveList(func()sourcewriterlist.List[Exp]{return f.Posts}),
          sourceTransitiveOption(func()sourceoption.Option[*Seqn]{return f.Body})},true
    }
    o,k:=sourceParsedMethodFields(x);if !k||o.partial{return nil,false};f:=o.fields
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),
       sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return f.Args}),
       sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return f.Returns}),
       sourceTransitiveList(func()sourcewriterlist.List[Exp]{return f.Pres}),
       sourceTransitiveList(func()sourcewriterlist.List[Exp]{return f.Posts}),
       sourceTransitiveOption(func()sourceoption.Option[*Seqn]{return f.Body})},true
 case *Field:return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),sourceTransitiveNode(x.Typ)},true
 case *LocalVar:return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),sourceTransitiveNode(x.Typ)},true
 case *LocalVarDecl:return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),sourceTransitiveNode(x.Typ)},true
 case *UnnamedLocalVarDecl:return []sourceTransitiveSlot{sourceTransitiveNode(x.Typ)},true
 case *NamedDomainAxiom:return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),sourceTransitiveNode(x.Exp)},true
 case *AnonymousDomainAxiom:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Result:return []sourceTransitiveSlot{sourceTransitiveNode(x.Typ)},true
 // Field is a first-list product child, despite omission by Nodes.
 case *FieldAccess:return []sourceTransitiveSlot{sourceTransitiveNode(x.Rcv),sourceTransitiveNode(x.Field)},true
 case *Seqn:return sourceTransitiveSeqnSlots(x)
 case *NewStmt:
    o,k:=sourceNewStmtListFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveNode(x.Lhs),sourceTransitiveList(func()sourcewriterlist.List[*Field]{return o.fields})},true
 case *MethodCall:
    if ScopedSourceMethodCallVectorsMarked(x){
       a,t,k:=ScopedSourceMethodCallVectors(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.methodName}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return a}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVar]{return t})},true
    }
    o,k:=sourceMethodCallListFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),
       sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.args}),
       sourceTransitiveList(func()sourcewriterlist.List[*LocalVar]{return o.targets})},true
 case *LocalVarAssign:return []sourceTransitiveSlot{sourceTransitiveNode(x.Lhs),sourceTransitiveNode(x.Rhs)},true
 case *FieldAssign:return []sourceTransitiveSlot{sourceTransitiveNode(x.Lhs),sourceTransitiveNode(x.Rhs)},true
 case *Refute:o,k:=sourceRefuteFields(x);if !k{return nil,false};return []sourceTransitiveSlot{sourceTransitiveNode(func()Exp{return o.exp})},true
 case *Assert:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Inhale:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Exhale:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Assume:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Fold:return []sourceTransitiveSlot{sourceTransitiveNode(x.Acc)},true
 case *Unfold:return []sourceTransitiveSlot{sourceTransitiveNode(x.Acc)},true
 case *Package:return []sourceTransitiveSlot{sourceTransitiveNode(x.Wand),sourceTransitiveNode(x.ProofScript)},true
 case *Apply:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *If:return []sourceTransitiveSlot{sourceTransitiveNode(x.Cond),sourceTransitiveNode(x.Thn),sourceTransitiveNode(x.Els)},true
 case *While:
    if x.sourceOutlineWhile!=nil{
       cond,invs,body,k:=ScopedSourceControlWhileFields(x);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveNode(func()Exp{return cond}),sourceTransitiveOutlineLegacyVector(len(invs.values),func(i int)(Node,bool){v:=invs.values[i];return v,sourcePureFunctionNodeOwned(v)}),sourceTransitiveNode(func()*Seqn{return body})},true
    }
    o,k:=sourceParsedWhileFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveNode(x.Cond),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.invs}),sourceTransitiveNode(x.Body)},true
 case *Label:
    if sourceGeneratedLabelMarked(x){invs,k:=sourceGeneratedLabelInvs(x);if !k{return nil,false};return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.name}),sourceTransitiveSeq(func()SourceDomainSeq[Exp]{return invs})},true}
    invs,k:=sourceParsedLabelFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()}),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return invs})},true
 case *Goto:return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Target()})},true
 case *Quasihavoc:
    o,k:=sourceParsedHavocFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveOption(func()sourceoption.Option[Exp]{return o.lhs}),sourceTransitiveNode(x.Exp)},true
 case *Quasihavocall:
    o,k:=sourceParsedHavocFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return o.vars}),sourceTransitiveOption(func()sourceoption.Option[Exp]{return o.lhs}),sourceTransitiveNode(x.Exp)},true
 }
 return sourceTransitiveExpressionSlots(n)
}
