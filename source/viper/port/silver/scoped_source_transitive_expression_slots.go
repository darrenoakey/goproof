// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Ast.scala215–221 selected actual expression/type first-list product slots.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTransitiveExpressionSlots(n Node)([]sourceTransitiveSlot,bool){
 if !sourcePureFunctionNodeOwned(n){return nil,false}
 if e,ok:=n.(Exp);ok&&sourceDerivedCollectionMarked(e){if _,known:=sourceDerivedCollectionKnown(e);!known{return nil,false}}
 switch x:=n.(type){
 case *FuncApp:
    if ScopedSourceFuncAppVectorMarked(x){
       a,k:=ScopedSourceFuncAppArgs(x);if !k||!a.lowerMarked{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.funcname}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return a.lower})},true
    }
    a,k:=ScopedSourceFuncAppListArgs(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.sourceListArgs.name}),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return a})},true
 case *PredicateAccess:
    if ScopedSourcePredicateAccessVectorMarked(x){
       a,k:=ScopedSourcePredicateAccessArgs(x);if !k||!a.lowerMarked{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return a.lower}),sourceTransitiveScalar(func(){_=x.predicateName})},true
    }
    a,k:=sourcePredicateAccessListArgs(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveList(func()sourcewriterlist.List[Exp]{return a}),sourceTransitiveScalar(func(){_=x.sourcePredicateList.name})},true
 case *PredicateInstance:
    o,k:=sourcePredicateInstanceFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.args})},true
 case *BackendFuncApp:
    o,k:=sourceBackendAppFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.args})},true
 case *DomainFuncApp:
    if sourceTerminationListMapAppMarked(x){if !sourceTerminationListMapAppKnown(x){return nil,false};o:=x.sourceTerminationListMapApp;return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.args}),sourceTransitiveScalar(func(){_=o.types})},true}
    if scopedSourceDomainAppMapNKnown(x){
       o:=x.sourceDomainAppMapN
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),sourceTransitiveSeq(func()SourceDomainSeq[Exp]{return o.args}),sourceTransitiveScalar(func(){_=o.types})},true
    }
    if scopedSourceDomainAppVec1Known(x){
       o:=x.sourceDomainAppVec1
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return o.args}),sourceTransitiveScalar(func(){_=o.types})},true
    }
    if x.sourceDomainApp!=nil{
       a,t,k:=ScopedSourceDomainAppFields(x);if !k||!a.lowerMarked{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.funcname}),sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return a.lower}),sourceTransitiveScalar(func(){_=t})},true
    }
    if scopedSourceDomainAppList1Known(x){
       o:=x.sourceDomainAppList1
       return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=o.name}),sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.args}),sourceTransitiveScalar(func(){_=o.types})},true
    }
    return nil,false
 case *FieldAccessPredicate:
    opt,k:=ScopedSourceAccessPermissionOption(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveNode(func()*FieldAccess{return x.loc}),sourceTransitiveOption(func()sourceoption.Option[Exp]{return opt})},true
 case *PredicateAccessPredicate:
    opt,k:=ScopedSourceAccessPermissionOption(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveNode(func()*PredicateAccess{return x.loc}),sourceTransitiveOption(func()sourceoption.Option[Exp]{return opt})},true
 case *ForPerm:
    o,k:=sourceForPermFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveList(func()sourcewriterlist.List[*LocalVarDecl]{return o.vars}),sourceTransitiveNode(func()ResourceAccess{return o.resource}),sourceTransitiveNode(func()Exp{return o.body})},true
 case *Forall,*Exists:
    q:=n.(QuantifiedExp)
    if ScopedSourceLibraryQuantifierMarked(q){
       o,k:=sourceLibraryQuantifierFields(q);if !k{return nil,false}
       return []sourceTransitiveSlot{sourceTransitiveSeq(func()SourceDomainSeq[*LocalVarDecl]{return o.vars}),sourceTransitiveSeq(func()SourceDomainSeq[*Trigger]{return o.triggers}),sourceTransitiveNode(func()Exp{return o.body})},true
    }
    o,k:=sourceQuantifiedProductFields(q);if !k{return nil,false}
    var triggers sourceTransitiveSlot
    if o.listMarked{triggers=sourceTransitiveLegacyList(func()*scopedSourceTriggerList[*Trigger]{return o.list})}else{triggers=sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*Trigger]{return o.triggers.lower})}
    return []sourceTransitiveSlot{sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{return o.variables.lower}),triggers,sourceTransitiveNode(func()Exp{return o.body})},true
 case *Trigger:
    if ScopedSourceExplicitTriggerMarked(x){a,k:=ScopedSourceExplicitTriggerTerms(x);if !k{return nil,false};return []sourceTransitiveSlot{sourceTransitiveVector(func()sourcewritervec.SourceWriterEffectVector[Exp]{return a})},true}
    if sourceGeneratedTriggerMarked(x){a,k:=sourceGeneratedTriggerTerms(x);if !k{return nil,false};return []sourceTransitiveSlot{sourceTransitiveLegacyList(func()*scopedSourceTriggerList[Exp]{return a})},true}
    a,k:=ScopedSourceLibraryTriggerTerms(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveList(func()sourcewriterlist.List[Exp]{return a})},true
 case *DecreasesTuple:
    o,k:=sourceDecreasesFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveSeq(func()SourceDomainSeq[Exp]{return o.tuple}),sourceTransitiveOption(func()sourceoption.Option[Exp]{return o.cond})},true
 case *DecreasesWildcard:
    if sourceGlobalWildcardKnown(x){return []sourceTransitiveSlot{sourceTransitiveOption(func()sourceoption.Option[Exp]{return x.sourceGlobalWildcard.condition})},true}
    o,k:=sourceDecreasesFields(x);if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveOption(func()sourceoption.Option[Exp]{return o.cond})},true
 case *DecreasesStar:if ScopedSourceDecreasesMarked(x){if _,known:=sourceDecreasesFields(x);!known{return nil,false}};return nil,true
 case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
    o,k:=sourceExplicitCollectionFields(n.(Exp));if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveList(func()sourcewriterlist.List[Exp]{return o.elems})},true
 case *RangeSeq:return []sourceTransitiveSlot{sourceTransitiveNode(x.Low),sourceTransitiveNode(x.High)},true
 case *SeqAppend:return []sourceTransitiveSlot{sourceTransitiveNode(x.Left),sourceTransitiveNode(x.Right)},true
 case *SeqIndex:return []sourceTransitiveSlot{sourceTransitiveNode(x.S),sourceTransitiveNode(x.Idx)},true
 case *SeqTake:return []sourceTransitiveSlot{sourceTransitiveNode(x.S),sourceTransitiveNode(x.N)},true
 case *SeqDrop:return []sourceTransitiveSlot{sourceTransitiveNode(x.S),sourceTransitiveNode(x.N)},true
 case *SeqContains:return []sourceTransitiveSlot{sourceTransitiveNode(x.Elem),sourceTransitiveNode(x.S)},true
 case *SeqUpdate:return []sourceTransitiveSlot{sourceTransitiveNode(x.S),sourceTransitiveNode(x.Idx),sourceTransitiveNode(x.Elem)},true
 case *SeqLength:return []sourceTransitiveSlot{sourceTransitiveNode(x.S)},true
 case *AnySetUnion,*AnySetIntersection,*AnySetSubset,*AnySetMinus:
    binary,k:=n.(interface{Left()Exp;Right()Exp});if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveNode(binary.Left),sourceTransitiveNode(binary.Right)},true
 case *AnySetContains:return []sourceTransitiveSlot{sourceTransitiveNode(x.Elem),sourceTransitiveNode(x.S)},true
 case *AnySetCardinality:return []sourceTransitiveSlot{sourceTransitiveNode(x.S)},true
 case *MapUpdate:return []sourceTransitiveSlot{sourceTransitiveNode(x.Base),sourceTransitiveNode(x.Key),sourceTransitiveNode(x.Value)},true
 case *MapLookup:return []sourceTransitiveSlot{sourceTransitiveNode(x.Base),sourceTransitiveNode(x.Key)},true
 case *MapContains:return []sourceTransitiveSlot{sourceTransitiveNode(x.Key),sourceTransitiveNode(x.Base)},true
 case *MapCardinality:return []sourceTransitiveSlot{sourceTransitiveNode(x.Base)},true
 case *MapDomain:return []sourceTransitiveSlot{sourceTransitiveNode(x.Base)},true
 case *MapRange:return []sourceTransitiveSlot{sourceTransitiveNode(x.Base)},true
 case *Maplet:return []sourceTransitiveSlot{sourceTransitiveNode(x.Key),sourceTransitiveNode(x.Value)},true
 case *CurrentPerm:return []sourceTransitiveSlot{sourceTransitiveNode(x.Res)},true
 case *EmptySeq:return []sourceTransitiveSlot{sourceTransitiveNode(x.ElemTyp)},true
 case *EmptySet:return []sourceTransitiveSlot{sourceTransitiveNode(x.ElemTyp)},true
 case *EmptyMultiset:return []sourceTransitiveSlot{sourceTransitiveNode(x.ElemTyp)},true
 case *EmptyMap:return []sourceTransitiveSlot{sourceTransitiveNode(x.KeyType),sourceTransitiveNode(x.ValueType)},true
 case *CondExp:return []sourceTransitiveSlot{sourceTransitiveNode(x.Cond),sourceTransitiveNode(x.Thn),sourceTransitiveNode(x.Els)},true
 case *Unfolding:return []sourceTransitiveSlot{sourceTransitiveNode(x.Acc),sourceTransitiveNode(x.Body)},true
 case *Applying:return []sourceTransitiveSlot{sourceTransitiveNode(x.Wand),sourceTransitiveNode(x.Body)},true
 case *Asserting:return []sourceTransitiveSlot{sourceTransitiveNode(x.A),sourceTransitiveNode(x.Body)},true
 case *Let:return []sourceTransitiveSlot{sourceTransitiveNode(x.Variable),sourceTransitiveNode(x.Exp),sourceTransitiveNode(x.Body)},true
 case *LabelledOld:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp),sourceTransitiveScalar(func(){_=x.OldLabel()})},true
 case *InhaleExhaleExp:return []sourceTransitiveSlot{sourceTransitiveNode(x.In),sourceTransitiveNode(x.Ex)},true
 case *Old:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Not:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *Minus:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *PermMinus:return []sourceTransitiveSlot{sourceTransitiveNode(x.Exp)},true
 case *EqCmp,*NeCmp,*And,*Or,*Implies,*MagicWand,*Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,
      *FractionalPerm,*PermDiv,*PermPermDiv,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp:
    binary,k:=n.(interface{Left()Exp;Right()Exp});if !k{return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveNode(binary.Left),sourceTransitiveNode(binary.Right)},true
 case *IntLit:return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.I()})},true
 case *TrueLit,*FalseLit,*NullLit,*FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm:return nil,true
 case *TypeVar:
    if !sourceDomainTypeKeyKnown(x){return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.Name()})},true
 case *DomainType:
    if !(scopedSourceListDomainTypeKnown(x)||scopedSourceEmptyDomainTypeKnown(x)||scopedSourceVectorDomainTypeKnown(x)||scopedSourceDomainTypeKnown(x)){return nil,false}
    // Primary partial map is a Map, not a Seq/Set. Derived full map
    // and second-list type parameters are not product slots.
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.domainName}),sourceTransitiveScalar(func(){_=x.partialTypVarsMap})},true
 case *BackendType:
    if !sourceBackendTypeKnown(x){return nil,false}
    return []sourceTransitiveSlot{sourceTransitiveScalar(func(){_=x.viperName}),sourceTransitiveScalar(func(){_=x.interpretations})},true
 case AtomicType:if _,k:=SourceMeasureTypeTag(x);!k{return nil,false};return nil,true
 case *SeqType:
    if !sourceSilverCollectionKnown(x){return nil,false};return []sourceTransitiveSlot{sourceTransitiveNode(x.ElementType)},true
 case *SetType:
    if !sourceSilverCollectionKnown(x){return nil,false};return []sourceTransitiveSlot{sourceTransitiveNode(x.ElementType)},true
 case *MultisetType:
    if !sourceSilverCollectionKnown(x){return nil,false};return []sourceTransitiveSlot{sourceTransitiveNode(x.ElementType)},true
 case *MapType:
    if !sourceSilverCollectionKnown(x){return nil,false};return []sourceTransitiveSlot{sourceTransitiveNode(x.KeyType),sourceTransitiveNode(x.ValueType)},true
 }
 return nil,false
}
