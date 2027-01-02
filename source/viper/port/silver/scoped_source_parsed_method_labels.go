// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Visitor.scala139–143/199–201 reduceTree/deepCollect for
// selected parsed Method body List nodes. Unknown receiver families
// remain technical, not inferred from native visitor projection.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceParsedMethodLabelChildren(n Node)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 if !sourcePureFunctionNodeOwned(n){return no,false}
 if e,ok:=n.(Exp);ok&&sourceDerivedCollectionMarked(e){if _,known:=sourceDerivedCollectionKnown(e);!known{return no,false}}
 // Actual source collection receivers from these original products.
 switch x:=n.(type){
 case *Seqn:return sourceParsedSeqnNodes(x)
 case *MethodCall:return sourceMethodCallListNodes(x)
 case *NewStmt:return sourceNewStmtListNodes(x)
 case *Label:return sourceParsedLabelNodes(x)
 case *While:return sourceParsedWhileNodes(x)
 case *Quasihavoc,*Quasihavocall:return sourceParsedHavocNodes(n.(Stmt))
 case *BackendFuncApp:return sourceBackendAppNodes(x)
 case *FuncApp:return sourceFuncAppListNodes(x)
 case *PredicateAccess:return sourcePredicateAccessListNodes(x)
 case *DomainFuncApp:
    if scopedSourceDomainAppList1Marked(x){return sourceDomainAppList1Nodes(x)}
    if scopedSourceDomainAppMapNMarked(x){v,known:=sourceDomainAppMapNNodes(x);return v.list,known&&v.list.Known()}
    return no,false
 case *ForPerm:return sourceForPermNodes(x)
 case *Forall,*Exists:
    q:=n.(QuantifiedExp);if !ScopedSourceLibraryQuantifierMarked(q){return no,false}
    // Reject mixed receiver family before requesting any concat.
    o,known:=sourceLibraryQuantifierFields(q);if !known||!o.vars.list.Known()||!o.triggers.list.Known(){return no,false}
    v,known:=sourceLibraryQuantifierNodes(q);return v.list,known&&v.list.Known()
 case *Trigger:return ScopedSourceLibraryTriggerNodes(x)
 case *BackendType:if !sourceBackendTypeKnown(x){return no,false};return sourcewriterlist.Nil[Node](),true
 case *DomainType:
    known:=false
    switch{
    case ScopedSourceDomainTypeMarked(x):known=scopedSourceDomainTypeKnown(x)
    case ScopedSourceEmptyDomainTypeMarked(x):known=scopedSourceEmptyDomainTypeKnown(x)
    case ScopedSourceVectorDomainTypeMarked(x):known=scopedSourceVectorDomainTypeKnown(x)
    case ScopedSourceListDomainTypeMarked(x):known=scopedSourceListDomainTypeKnown(x)
    }
    if !known{return no,false};return sourcewriterlist.Nil[Node](),true
 case *SeqType,*SetType,*MultisetType,*MapType:
    if sourceSilverCollectionMarked(x.(Type))&&!sourceSilverCollectionKnown(x.(Type)){return no,false}
    return sourcewriterlist.Nil[Node](),true

 case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:return sourceExplicitCollectionNodes(n.(Exp))
 }
 // Original fixed Nodes.scala arms each construct a concrete Seq
 // literal (List), then independent Typed singleton List concat.
 var r sourcewriterlist.List[Node]
 switch x:=n.(type){
 case *Goto,*LocalVarDecl,*UnnamedLocalVarDecl:
    r=sourcewriterlist.Nil[Node]()
 case *If:
    r=sourcewriterlist.Literal[Node](x.Cond(),x.Thn(),x.Els())
 case *Package:
    if !sourceParsedProductAdmitted(x){return no,false}
    r=sourcewriterlist.Literal[Node](x.Wand(),x.ProofScript())
 case *Apply:
    if !sourceParsedProductAdmitted(x){return no,false}
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *Assert:
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *Assume:
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *Inhale:
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *Exhale:
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *Fold:
    r=sourcewriterlist.Literal[Node](x.Acc())
 case *Unfold:
    r=sourcewriterlist.Literal[Node](x.Acc())
 case *LocalVarAssign:
    lhs,ok:=x.Lhs().(*LocalVar);if !ok{return no,false};r=sourcewriterlist.Literal[Node](lhs,x.Rhs())
 case *FieldAssign:
    lhs,ok:=x.Lhs().(*FieldAccess);if !ok{return no,false};r=sourcewriterlist.Literal[Node](lhs,x.Rhs())
 case *LocalVarDeclStmt:
    r=sourcewriterlist.Literal[Node](x.Decl())
 case *FieldAccess:
    r=sourcewriterlist.Literal[Node](x.Rcv())
 case *PredicateAccessPredicate:
    option,known:=ScopedSourceAccessPermissionOption(x);if !known{return no,false}
    loc:=sourcewriterlist.Literal[Node](x.Loc())
    permission:=sourcewriterlist.Nil[Node]()
    if option.IsDefined(){permission=sourcewriterlist.Literal[Node](option.Get())}
    r=sourcewriterlist.Concat(loc,permission)
 case *FieldAccessPredicate:
    if _,known:=ScopedSourceAccessPermissionOption(x);!known{return no,false}
    extracted:=sourceoption.Some(&sourceAccessNodesPair{x.Loc(),x.Perm()})
    pair:=extracted.Get()
    r=sourcewriterlist.Literal[Node](pair.loc,pair.perm)
 case *MagicWand:
    r=sourcewriterlist.Literal[Node](x.Left(),x.Right())
 case *Unfolding:
    r=sourcewriterlist.Literal[Node](x.Acc(),x.Body())
 case *Applying:
    r=sourcewriterlist.Literal[Node](x.Wand(),x.Body())
 case *Asserting:
    r=sourcewriterlist.Literal[Node](x.A(),x.Body())
 case *CurrentPerm:
    r=sourcewriterlist.Literal[Node](x.Res())
 case *CondExp:
    r=sourcewriterlist.Literal[Node](x.Cond(),x.Thn(),x.Els())
 case *Let:
    r=sourcewriterlist.Literal[Node](x.Variable(),x.Exp(),x.Body())
 case *Old:
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *LabelledOld:
    r=sourcewriterlist.Literal[Node](x.Exp())
 case *InhaleExhaleExp:
    r=sourcewriterlist.Literal[Node](x.In(),x.Ex())
 case *IntLit,*TrueLit,*FalseLit,*NullLit,*LocalVar,*FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm,
      *IntT,*BoolT,*PermT,*RefT,*InternalTypeObjT,*WandT,*TypeVar:
    r=sourcewriterlist.Nil[Node]()
 case *EmptySeq:
    r=sourcewriterlist.Literal[Node](x.ElemTyp())
 case *EmptySet:
    r=sourcewriterlist.Literal[Node](x.ElemTyp())
 case *EmptyMultiset:
    r=sourcewriterlist.Literal[Node](x.ElemTyp())
 case *EmptyMap:
    r=sourcewriterlist.Literal[Node](x.KeyType(),x.ValueType())
 case *RangeSeq:
    r=sourcewriterlist.Literal[Node](x.Low(),x.High())
 case *SeqAppend:
    r=sourcewriterlist.Literal[Node](x.Left(),x.Right())
 case *SeqIndex:
    r=sourcewriterlist.Literal[Node](x.S(),x.Idx())
 case *SeqTake:
    r=sourcewriterlist.Literal[Node](x.S(),x.N())
 case *SeqDrop:
    r=sourcewriterlist.Literal[Node](x.S(),x.N())
 case *SeqContains:
    r=sourcewriterlist.Literal[Node](x.Elem(),x.S())
 case *SeqUpdate:
    r=sourcewriterlist.Literal[Node](x.S(),x.Idx(),x.Elem())
 case *SeqLength:
    r=sourcewriterlist.Literal[Node](x.S())
 case *Maplet:
    r=sourcewriterlist.Literal[Node](x.Key(),x.Value())
 case *MapUpdate:
    r=sourcewriterlist.Literal[Node](x.Base(),x.Key(),x.Value())
 case *MapLookup:
    r=sourcewriterlist.Literal[Node](x.Base(),x.Key())
 case *MapContains:
    r=sourcewriterlist.Literal[Node](x.Key(),x.Base())
 case *MapCardinality:
    r=sourcewriterlist.Literal[Node](x.Base())
 case *MapDomain:
    r=sourcewriterlist.Literal[Node](x.Base())
 case *MapRange:
    r=sourcewriterlist.Literal[Node](x.Base())
 case BinExp:
    if !scopedSourceOutlineLabelNode(n){return no,false};r=sourcewriterlist.Literal[Node](x.Left(),x.Right())
 case UnExp:
    if !scopedSourceOutlineLabelNode(n){return no,false};r=sourcewriterlist.Literal[Node](x.Exp())
 default:return no,false
 }
 if t,ok:=n.(Typed);ok{typ:=t.Typ();return sourcewriterlist.Concat(r,sourcewriterlist.Literal[Node](typ)),true}
 return r,true
}
func sourceParsedMethodLabelReduce(n Node,active map[Node]bool)(sourcewriterlist.List[*Label],bool){
 var no sourcewriterlist.List[*Label]
 if !sourcePureFunctionNodeOwned(n)||active[n]{return no,false}
 active[n]=true;defer delete(active,n)
 children,known:=sourceParsedMethodLabelChildren(n);if !known{return no,false}
 subResults,known:=sourcewriterlist.MapQualified(children,func(c Node)(sourcewriterlist.List[*Label],bool){return sourceParsedMethodLabelReduce(c,active)})
 if !known{return no,false}
 // Actual rule is evaluated only after complete child map. Matching
 // current label singleton created before separate vs.flatten.
 label,matchLabel:=n.(*Label)
 current:=sourcewriterlist.Nil[*Label]();if matchLabel{current=sourcewriterlist.Literal(label)}
 flattened,known:=sourcewriterlist.FlatMapSeq(subResults,func(v sourcewriterlist.List[*Label])(sourcewriterlist.List[*Label],sourcewritervec.SourceWriterEffectVector[*Label],bool){return v,sourcewritervec.SourceWriterEffectVector[*Label]{},v.Known()})
 if !known{return no,false}
 if matchLabel{return sourcewriterlist.Concat(current,flattened),true};return flattened,true
}
func sourceParsedMethodLabels(root *Seqn)(sourcewriterlist.List[*Label],bool){
 // Node.deepCollect delegates actual Seq(this).flatMap; original
 // reduction returns the actual child result's completely mapped List.
 return sourcewriterlist.FlatMapSeq(sourcewriterlist.Literal[Node](root),func(n Node)(sourcewriterlist.List[*Label],sourcewritervec.SourceWriterEffectVector[*Label],bool){
    values,known:=sourceParsedMethodLabelReduce(n,make(map[Node]bool))
    return values,sourcewritervec.SourceWriterEffectVector[*Label]{},known
 })
}
