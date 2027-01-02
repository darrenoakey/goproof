// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original QuantifiedPermissions.scala57–73 quantifiedFields.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceQuantifiedFieldsTriggerSeq(q QuantifiedExp)(SourceDomainSeq[*Trigger],bool){
    var no SourceDomainSeq[*Trigger]
    if ScopedSourceLibraryQuantifierMarked(q){o,k:=sourceLibraryQuantifierFields(q);if !k{return no,false};return o.triggers,true}
    fields,k:=scopedSourceLowerQuantifierFields(q);if !k||fields.listMarked||!fields.vector.lowerMarked{return no,false}
    return SourceDomainSeqVector(fields.vector.lower),true
}
func sourceQuantifiedFieldsCollectTriggers(q QuantifiedExp,fields *ScopedSourceQuantifiedFieldSet)bool{
    // Original complete triggers.flatMap(_.exps) before independent
    // collect of FieldAccess.field, then the actual linked addAll.
    triggers,k:=sourceQuantifiedFieldsTriggerSeq(q);if !k{return false}
    apply:=func(e Exp)(*Field,bool,bool){
        if !sourcePureFunctionNodeOwned(e){return nil,false,false}
        x,matched:=e.(*FieldAccess);if !matched{return nil,false,true}
        f,k:=ScopedSourceSiliconSnapshotField(x);return f,true,k
    }
    if triggers.list.Known(){
        // Actual List.flatMap may return retained List or fitting
        // Vector inner products; original independent collect.
        terms,k:=sourcewriterlist.FlatMapSeqIteratorQualified(triggers.list,func(t *Trigger)(sourcewriterlist.List[Exp],sourcewritervec.SourceWriterEffectVector[Exp],bool){
            v,k:=sourcePrettyTriggerTerms(t);return v.list,v.vector,k&&v.known()
        });if !k{return false}
        selected,k:=sourcewriterlist.CollectQualified(terms,apply);if !k{return false}
        it,k:=sourcewriterlist.NewSourceListIterator(selected);if !k{return false}
        for{more,k:=it.HasNext();if !k{return false};if !more{return true};f,k:=it.Next();if !k||!fields.addOne(f){return false}}
    }
    // Corrected actual fitting VectorBuilder/iterator flatMap, then
    // independent actual strict collect builder/iterator, finally
    // original LinkedHashSet.addAll via Vector's iterator (zero
    // uses the logical Vector.emptyIterator).
    terms,k:=sourceFittingVectorFlatMap(triggers.vector,sourcePrettyTriggerTerms);if !k{return false}
    selected,k:=sourcewritervec.CollectFittingVectorIterator(terms,apply);if !k{return false}
    if selected.Len()==0{return true}
    it,k:=sourcewritervec.NewSourceFittingVectorIterator(selected);if !k{return false}
    for{more,k:=it.HasNext();if !k{return false};if !more{return true};f,k:=it.Next();if !k||!fields.addOne(f){return false}}
}
func sourceQuantifiedFieldProbe(n Node)(int,bool){
    switch q:=n.(type){
    case *Forall:
        match,k:=sourceQuantifiedPermissionMatch(q);if !k{return 0,false}
        if match.IsDefined(){if _,yes:=match.Get().access.(*FieldAccessPredicate);yes{return 1,true}}
        // Original fallback Forall case, independently selected.
        if _,k:=sourceQuantifiedFieldsTriggerSeq(q);!k{return 0,false};return 2,true
    case *Exists:
        if _,k:=sourceQuantifiedFieldsTriggerSeq(q);!k{return 0,false};return 3,true
    default:return 0,true
    }
}
func sourceQuantifiedFieldVisit(n Node,fields *ScopedSourceQuantifiedFieldSet)bool{
    matched,k:=sourceQuantifiedFieldProbe(n);if !k{return false};if matched==0{return true}
    // Visitor.visit checks isDefinedAt then separately applies original
    // case sequence, including a fresh QuantifiedPermission extractor.
    switch q:=n.(type){
    case *Forall:
        match,k:=sourceQuantifiedPermissionMatch(q);if !k{return false}
        if match.IsDefined(){
            if acc,yes:=match.Get().access.(*FieldAccessPredicate);yes{
                if matched!=1{return false};f,k:=ScopedSourceSiliconSnapshotQPFieldLocation(acc);return k&&fields.addOne(f)
            }
        }
        if matched!=2{return false};return sourceQuantifiedFieldsCollectTriggers(q,fields)
    case *Exists:if matched!=3{return false};return sourceQuantifiedFieldsCollectTriggers(q,fields)
    default:return false
    }
}
func ScopedSourceSiliconQuantifiedFields(root Member,program *Program)(*ScopedSourceQuantifiedFieldSet,bool){
    fields,k:=sourceNewQuantifiedFieldSet();if !k{return nil,false}
    collect:=func(n Node)bool{return sourceProgramPreorder(n,func(x Node)bool{return sourceQuantifiedFieldVisit(x,fields)},make(map[Node]bool))}
    if !sourceQuantifiedDependencyForeach(root,collect,program){return nil,false}
    return fields,true
}
