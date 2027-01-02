// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala554–565, Nodes.scala40: actual selected source Domain
// first-list families, original scope/check and metadata reconstruction.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
func scopedSourceDomainMarked(d *Domain)bool{
    return ScopedSourceDomainVectorMarked(d)||ScopedSourceDomainListMarked(d)||ScopedSourceDomainMixedMarked(d)||sourceParsedDomainSignatureMarked(d)
}
func scopedSourceDomainFields(d *Domain)(ScopedSourceMixedDomainFields,sourceoption.Option[*sourceInterpretationMap],bool){
    var no ScopedSourceMixedDomainFields
    var noO sourceoption.Option[*sourceInterpretationMap]
    switch{
    case sourceParsedDomainSignatureMarked(d):return no,noO,false // actual null primary funcs/axioms: not a final source Domain
    case ScopedSourceDomainVectorMarked(d):
        f,known:=ScopedSourceDomainVectorFieldsOf(d);if !known{return no,noO,false}
        return ScopedSourceMixedDomainFields{Functions:SourceDomainSeqVector(f.Functions),Axioms:SourceDomainSeqVector(f.Axioms),TypVars:SourceDomainSeqList(d.sourceDomainVectors.typVars)},d.sourceDomainVectors.interpretations,true
    case ScopedSourceDomainListMarked(d):
        f,known:=ScopedSourceDomainListFieldsOf(d);if !known{return no,noO,false}
        return ScopedSourceMixedDomainFields{Functions:SourceDomainSeqList(f.Functions),Axioms:SourceDomainSeqList(f.Axioms),TypVars:SourceDomainSeqList(f.TypVars)},d.sourceDomainLists.interpretations,true
    case ScopedSourceDomainMixedMarked(d):
        f,known:=scopedSourceMixedDomainFields(d);if !known{return no,noO,false}
        return f,d.sourceDomainMixed.interpretations,true
    default:return no,noO,false
    }
}
func sourceDomainCovariant[A,B any](v SourceDomainSeq[A])(SourceDomainSeq[B],bool){
    var no SourceDomainSeq[B]
    if !v.known(){return no,false}
    if v.list.Known(){r,known:=sourcewriterlist.CovariantView[A,B](v.list);return SourceDomainSeqList(r),known}
    r,known:=sourcewritervec.CovariantView[A,B](v.vector);return SourceDomainSeqVector(r),known
}
func sourceDomainConcat[A any](l,r SourceDomainSeq[A])(SourceDomainSeq[A],bool){
    var no SourceDomainSeq[A]
    if !l.known()||!r.known(){return no,false}
    if l.list.Known(){
        if r.list.Known(){return SourceDomainSeqList(sourcewriterlist.Concat(l.list,r.list)),true}
        return SourceDomainSeqList(sourcewriterlist.AppendVector(l.list,r.vector)),true
    }
    if r.list.Known(){
        if r.list.IsEmpty(){return l,true}
        v,known:=sourcewritervec.BuildFrom(l.vector,append(l.vector.Values(),r.list.Values()...))
        return SourceDomainSeqVector(v),known
    }
    v,known:=sourcewritervec.Concat(l.vector,r.vector)
    return SourceDomainSeqVector(v),known
}
func scopedSourceDomainNodes(d *Domain)(SourceDomainSeq[Node],bool){
    var no SourceDomainSeq[Node]
    f,_,known:=scopedSourceDomainFields(d);if !known{return no,false}
    funcs,known:=sourceDomainCovariant[*DomainFunc,Node](f.Functions);if !known{return no,false}
    axioms,known:=sourceDomainCovariant[DomainAxiom,Node](f.Axioms);if !known{return no,false}
    r,known:=sourceDomainConcat(funcs,axioms);if !known{return no,false}
    types,known:=sourceDomainCovariant[*TypeVar,Node](f.TypVars);if !known{return no,false}
    return sourceDomainConcat(r,types)
}
func sourceDomainMetadataSlot[A any](slot any,native []A,source SourceDomainSeq[A])bool{
    s,ok:=slot.([]A)
    return ok&&reflect.ValueOf(s).Pointer()==reflect.ValueOf(native).Pointer()&&source.matches(s)
}
func scopedSourceDomainWithMeta(d *Domain,second []any)(*Domain,bool){
    f,opt,known:=scopedSourceDomainFields(d)
    if !known||len(second)!=3{return nil,false}
    ch:=d.Children()
    if len(ch)!=5{return nil,false}
    name,ok:=ch[0].(string);if !ok||name!=d.name{return nil,false}
    if !sourceDomainMetadataSlot(ch[1],d.functions,f.Functions)||!sourceDomainMetadataSlot(ch[2],d.axioms,f.Axioms)||!sourceDomainMetadataSlot(ch[3],d.typVars,f.TypVars){return nil,false}
    interpretation,ok:=ch[4].(rt.Option[rt.Map[string,string]]);if !ok||!sourceInterpretationOptionMatches(interpretation,opt){return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
    switch{
    case ScopedSourceDomainVectorMarked(d):return NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:f.Functions.vector,Axioms:f.Axioms.vector},pos,info,trafo)
    case ScopedSourceDomainListMarked(d):return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:f.Functions.list,Axioms:f.Axioms.list,TypVars:f.TypVars.list},opt,pos,info,trafo)
    case ScopedSourceDomainMixedMarked(d):return NewScopedSourceMixedDomain(name,f,pos,info,trafo)
    default:return nil,false
    }
}
func scopedSourceDomainCheck(d *Domain)[]*ConsistencyError{
    f,opt,known:=scopedSourceDomainFields(d)
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Domain check owner"})}
    result,known:=d.check.GetQualified(func()([]*ConsistencyError,bool){
        // Original typVars.nonEmpty then interpretations.nonEmpty.
        var nonEmpty bool
        if f.TypVars.list.Known(){nonEmpty=!f.TypVars.list.IsEmpty()}else{nonEmpty=f.TypVars.vector.Len()!=0}
        var errors sourcewriterlist.List[*ConsistencyError]
        if nonEmpty&&opt.IsDefined(){errors=sourcewriterlist.Literal(NewConsistencyError("Interpreted domains cannot have type arguments.",d.pos))}else{errors=sourcewriterlist.Nil[*ConsistencyError]()}
        d.sourceDomainCheck=errors
        return errors.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(d.sourceDomainCheck,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Domain check cache"})};return result
}
