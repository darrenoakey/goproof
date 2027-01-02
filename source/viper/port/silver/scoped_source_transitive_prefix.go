// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Ast.scala213–221 actual check prefix owner. Legacy selected source
// cons owners are iterated in place, never reconstructed from native slices.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTransitivePrefix struct{
 list sourcewriterlist.List[*ConsistencyError]
 vector sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
 legacy *scopedSourceTriggerList[*ConsistencyError]
 legacyKnown bool
}
func sourceTransitiveListPrefix(v sourcewriterlist.List[*ConsistencyError],known bool)(sourceTransitivePrefix,bool){
 return sourceTransitivePrefix{list:v},known&&v.Known()
}
func sourceTransitiveVectorPrefix(v sourcewritervec.SourceWriterEffectVector[*ConsistencyError],known bool)(sourceTransitivePrefix,bool){return sourceTransitivePrefix{vector:v},known&&v.Known()}
func sourceTransitiveLegacyPrefix(v *scopedSourceTriggerList[*ConsistencyError],known bool)(sourceTransitivePrefix,bool){
 return sourceTransitivePrefix{legacy:v,legacyKnown:known},known
}
func sourceTransitiveCheckPrefix(n Node)(sourceTransitivePrefix,bool){
 var no sourceTransitivePrefix
 if !sourcePureFunctionNodeOwned(n){return no,false}
 list:=func(v sourcewriterlist.List[*ConsistencyError],native []*ConsistencyError)(sourceTransitivePrefix,bool){return sourceTransitiveListPrefix(v,sourceProgramListMatches(v,native))}
 // Demand existing original concrete Lazy before reading its
 // retained owner. Native result is only projection correspondence.
 switch x:=n.(type){
 case *Program:
    if _,k:=ScopedSourceProgramFieldsOf(x);!k{return no,false}
    v:=sourceProgramCheck(x);return list(x.sourceProgram.check,v)
 case *Domain:
    if _,_,k:=scopedSourceDomainFields(x);!k{return no,false}
    v:=scopedSourceDomainCheck(x);return list(x.sourceDomainCheck,v)
 case *DomainFunc:
    if !scopedSourceDomainFuncKnown(x){return no,false}
    v:=scopedSourceDomainFuncCheck(x);return list(x.sourceDomainFunc.check,v)
 case *Function:
    if ScopedSourceGlobalFunctionMarked(x){o,k:=scopedSourceGlobalFunctionFields(x);if !k{return no,false};v:=sourceGlobalFunctionCheck(x);return list(o.check,v)}
    if ScopedSourcePureFunctionMarked(x){v,k:=ScopedSourcePureFunctionCheckVector(x);return sourceTransitiveVectorPrefix(v,k)}
    if _,k:=ScopedSourceLibraryFunctionFieldsOf(x);!k{return no,false}
    v:=sourceLibraryFunctionCheck(x);return list(x.sourceLibraryFunction.check,v)
 case *Predicate:
    if ScopedSourcePredicateMarked(x){if _,k:=ScopedSourcePredicateFieldsOf(x);!k{return no,false};_=scopedSourcePredicateCheck(x);o:=x.sourcePredicate;return sourceTransitiveListPrefix(o.check,o.check.Known())}
    o,k:=sourceParsedPredicateFields(x);if !k||o.partial{return no,false}
    _=sourceParsedPredicateCheck(x);return sourceTransitiveListPrefix(o.check,o.check.Known())
 case *Method:
    if x.sourceTerminationMethod!=nil{
       v,k:=sourceTerminationMixedMethodCheck(x);if !k{return no,false}
       if v.list.Known(){return sourceTransitiveListPrefix(v.list,true)}
       return sourceTransitiveVectorPrefix(v.vector,v.vector.Known())
    }
    if ScopedSourceDefaultMethodMarked(x){v,k:=ScopedSourceDefaultMethodCheckVector(x);return sourceTransitiveVectorPrefix(v,k)}
    if ScopedSourceLibraryMethodMarked(x){if _,k:=ScopedSourceLibraryMethodFieldsOf(x);!k{return no,false};v:=sourceLibraryMethodCheck(x);return list(x.sourceLibraryMethod.check,v)}
    o,k:=sourceParsedMethodFields(x);if !k||o.partial{return no,false}
    v:=sourceParsedMethodCheck(x);return list(o.check,v)
 case *Field,*LocalVar,*NamedDomainAxiom,*AnonymousDomainAxiom:
    v,k:=sourceFixedMemberCheck(n);return sourceTransitiveListPrefix(v,k)
 case *LocalVarAssign,*FieldAssign,*Assert,*Inhale,*Exhale,*Assume,*Fold,*Unfold,*Package,*Apply,*If:
    v,k:=sourceFixedStatementCheck(n.(Stmt));return sourceTransitiveListPrefix(v,k)
 case *NewStmt,*MethodCall:
    v,k:=sourceCallNewCheck(n.(Stmt));return sourceTransitiveListPrefix(v,k)
 case *While:
    if x.sourceOutlineWhile!=nil{v,k:=sourceControlWhileCheck(x);return sourceTransitiveListPrefix(v,k)}
    o,k:=sourceParsedWhileFields(x);if !k{return no,false}
    v:=sourceParsedWhileCheck(x);return list(o.check,v)
 case *Label:
    if sourceGeneratedLabelMarked(x){v,k:=sourceGeneratedLabelCheck(x);return sourceTransitiveListPrefix(v,k)}
    _,k:=sourceParsedLabelFields(x);if !k{return no,false}
    v:=sourceParsedLabelCheck(x);return list(x.sourceParsedLabel.check,v)
 case *Quasihavoc,*Quasihavocall:
    s:=n.(Stmt);o,k:=sourceParsedHavocFields(s);if !k{return no,false}
    v:=sourceParsedHavocCheck(s);return list(o.check,v)
 case *Forall,*Exists:
    v,k:=sourceFullQuantifierCheck(n.(QuantifiedExp));return sourceTransitiveLegacyPrefix(v,k)
 case *ForPerm:
    o,k:=sourceForPermFields(x);if !k{return no,false}
    v:=sourceForPermCheck(x);return list(o.check,v)
 case *FuncApp:
    if ScopedSourceFuncAppVectorMarked(x){v,k:=ScopedSourceFuncAppCheckVector(x);return sourceTransitiveVectorPrefix(v,k)}
    if _,k:=ScopedSourceFuncAppListArgs(x);!k{return no,false}
    v:=sourceFuncAppListCheck(x);return list(x.sourceListArgs.check,v)
 case *PredicateAccess:
    if ScopedSourcePredicateAccessVectorMarked(x){
       a,k:=ScopedSourcePredicateAccessArgs(x);if !k||!a.lowerMarked{return no,false}
       native:=scopedSourcePredicateAccessCheck(x,a);v:=x.sourcePredicateCheck
       return sourceTransitiveVectorPrefix(v,SourceDomainSeqVector(v).matches(native))
    }
    if _,k:=sourcePredicateAccessListArgs(x);!k{return no,false}
    v:=sourcePredicateAccessListCheck(x);return list(x.sourcePredicateList.check,v)
 case *PredicateInstance:
    o,k:=sourcePredicateInstanceFields(x);if !k{return no,false}
    v:=sourcePredicateInstanceCheck(x);return list(o.check,v)
 case *BackendFuncApp:
    o,k:=sourceBackendAppFields(x);if !k{return no,false}
    v:=sourceBackendAppCheck(x);return list(o.check,v)
 case *DomainFuncApp:
    if sourceTerminationListMapAppMarked(x){if !sourceTerminationListMapAppKnown(x){return no,false};native:=sourceTerminationListMapAppCheck(x);return list(x.sourceTerminationListMapApp.check,native)}
    if scopedSourceDomainAppMapNKnown(x){
       native:=sourceDomainAppMapNCheck(x);o:=x.sourceDomainAppMapN
       if o.args.list.Known(){return list(o.checkList,native)}
       return sourceTransitiveVectorPrefix(o.checkVec,SourceDomainSeqVector(o.checkVec).matches(native))
    }
    if scopedSourceDomainAppList1Known(x){v:=sourceDomainAppList1Check(x);return list(x.sourceDomainAppList1.check,v)}
    if scopedSourceDomainAppVec1Known(x){
       native:=sourceDomainAppVec1Check(x);v:=x.sourceDomainAppVec1.check
       return sourceTransitiveVectorPrefix(v,SourceDomainSeqVector(v).matches(native))
    }
    if x.sourceDomainApp!=nil{v,k:=ScopedSourceDomainFuncAppCheckVector(x);return sourceTransitiveVectorPrefix(v,k)}
    return no,false
 case *FieldAccessPredicate:
    if _,k:=ScopedSourceAccessPermissionOption(x);!k{return no,false}
    _=sourceAccessOptionCheck(x);return sourceTransitiveLegacyPrefix(x.sourcePermissionOption.check,x.sourcePermissionOption.checkKnown)
 case *PredicateAccessPredicate:
    if _,k:=ScopedSourceAccessPermissionOption(x);!k{return no,false}
    _=sourceAccessOptionCheck(x);return sourceTransitiveLegacyPrefix(x.sourcePermissionOption.check,x.sourcePermissionOption.checkKnown)
 case *DecreasesTuple:
    o,k:=sourceDecreasesFields(x);if !k{return no,false}
    v:=sourceDecreasesCheck(x,&x.check)
    if o.check.list.Known(){return list(o.check.list,v)}
    return sourceTransitiveVectorPrefix(o.check.vector,o.check.matches(v))
 case *DecreasesWildcard:
    if sourceGlobalWildcardKnown(x){v:=sourceGlobalWildcardCheck(x);return list(x.sourceGlobalWildcard.check,v)}
    o,k:=sourceDecreasesFields(x);if !k{return no,false}
    v:=sourceDecreasesCheck(x,&x.check);return list(o.check.list,v)
 case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
    o,k:=sourceExplicitCollectionFields(n.(Exp));if !k{return no,false}
    v:=n.Check();return list(o.check,v)
 case *RangeSeq,*SeqAppend,*SeqIndex,*SeqTake,*SeqDrop,*SeqContains,*SeqUpdate,*SeqLength:
    v,k:=sourceSeqCheck(n.(Exp));return sourceTransitiveListPrefix(v,k)
 case *AnySetUnion,*AnySetIntersection,*AnySetSubset,*AnySetMinus,*AnySetContains,*AnySetCardinality,*MapUpdate,*MapLookup,*MapContains,*MapCardinality,*MapDomain,*MapRange:
    v,k:=sourceSetMapCheck(n.(Exp));return sourceTransitiveListPrefix(v,k)
 case *EqCmp,*NeCmp,*Or,*Implies,*Not,*InhaleExhaleExp,*FractionalPerm,*PermDiv,*PermPermDiv,*CondExp,*Unfolding,*Applying,*Asserting,*Old,*LabelledOld,*Let:
    v,k:=sourceFixedExpressionCheck(n.(Exp));return sourceTransitiveListPrefix(v,k)
 case *DomainType:
    switch{
    case scopedSourceListDomainTypeKnown(x):v:=sourceListDomainTypeCheck(x);return list(x.sourceListDomainType.check,v)
    case scopedSourceEmptyDomainTypeKnown(x):v:=sourceEmptyDomainTypeCheck(x);return list(x.sourceEmptyDomainType.check,v)
    case scopedSourceVectorDomainTypeKnown(x):v:=sourceVectorDomainTypeCheck(x);return list(x.sourceVectorDomainType.check,v)
    case scopedSourceDomainTypeKnown(x):v:=sourceDomainTypeCheck(x);return list(x.sourceDomainType.check,v)
    }
    return no,false
 // Explicit original trait-default check only. No native nil inference.
 case *Seqn:if _,k:=sourceTransitiveSeqnSlots(x);!k{return no,false}
 case *Trigger:if _,k:=scopedSourceTriggerProductFields(x);!k{return no,false}
 case *TypeVar:if !sourceDomainTypeKeyKnown(x){return no,false}
 case AtomicType:if _,k:=SourceMeasureTypeTag(x);!k{return no,false}
 case *SeqType,*SetType,*MultisetType,*MapType:if _,k:=sourceSilverCollectionFields(n.(Type));!k{return no,false}
 case *Refute:if _,known:=sourceRefuteFields(x);!known{return no,false}
 case *DecreasesStar:if ScopedSourceDecreasesMarked(x){if _,known:=sourceDecreasesFields(x);!known{return no,false}}
 case *Goto,*LocalVarDecl,*UnnamedLocalVarDecl,*Result,*FieldAccess,
      *IntLit,*TrueLit,*FalseLit,*NullLit,*FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm,
      *Maplet,*CurrentPerm,*EmptySeq,*EmptySet,*EmptyMultiset,*EmptyMap,
      *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*And,*MagicWand,*Minus,*PermMinus,
      *PermAdd,*PermSub,*PermMul,*IntPermMul,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp:
 default:return no,false
 }
 carrier,k:=n.(interface{sourceNodeBase()*NodeBase});if !k{return no,false}
 base:=carrier.sourceNodeBase();if base==nil||base.Self()!=n{return no,false}
 v:=base.sourceDefaultCheck.Get(func()sourcewriterlist.List[*ConsistencyError]{return sourcewriterlist.Nil[*ConsistencyError]()})
 return sourceTransitiveListPrefix(v,true)
}
