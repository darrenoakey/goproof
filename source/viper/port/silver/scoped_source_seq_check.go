// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Expression.scala801–892 actual selected sequence expression Check.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceSeqCheckParts(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 integer:=func(get func()Exp,message string)(sourcewriterlist.List[*ConsistencyError],bool){
    valid,k:=sourceSingletonDomainSubtype(get().Typ(),Int);if !k{return no,false}
    if !valid{return sourcewriterlist.Literal(NewConsistencyError(message+rt.Str(get().Typ()),get().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 }
 sequence:=func(get func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    t:=get().Typ();if !sourcePureFunctionNodeOwned(t){return no,false}
    if _,ok:=t.(*SeqType);!ok{return sourcewriterlist.Literal(NewConsistencyError("Expected sequence type but found "+rt.Str(get().Typ()),get().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 }
 elementType:=func(get func()Exp)(Type,bool){
    t,ok:=get().Typ().(*SeqType);if !ok||!sourceSilverCollectionKnown(t){return nil,false}
    return t.ElementType(),true
 }
 compatible:=func(seq,elem func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    // Original argument s.typ.asInstanceOf[SeqType].elementType
    // before Typed.isSubtype callback reads elem.typ.
    receiver:=elem()
    want,k:=elementType(seq);if !k{return no,false}
    valid,k:=sourceSingletonDomainSubtype(receiver.Typ(),want);if !k{return no,false}
    if !valid{want,k=elementType(seq);if !k{return no,false};return sourcewriterlist.Literal(NewConsistencyError("Expected type "+rt.Str(want)+" but found "+rt.Str(elem().Typ()),elem().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 }
 index:=func(seq,idx func()Exp,message string)(sourcewriterlist.List[*ConsistencyError],bool){
    a,k:=sequence(seq);if !k{return no,false}
    b,k:=integer(idx,message);if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 }
 switch x:=e.(type){
 case *RangeSeq:
    a,k:=integer(x.Low,"First parameter of range-sequence expression must be Int, but found ");if !k{return no,false}
    b,k:=integer(x.High,"Second parameter of range-sequence expression must be Int, but found ");if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 case *SeqAppend:
    a,b:=x.Right().Typ(),x.Left().Typ();same,k:=SourceTypeEqual(a,b);if !k{return no,false}
    if !same{return sourcewriterlist.Literal(NewConsistencyError("Left and right sequence types of sequence-append expression must match, but found "+rt.Str(x.Left().Typ())+" and "+rt.Str(x.Right().Typ())+".",x.Left().Pos())),true}
    return sourcewriterlist.Nil[*ConsistencyError](),true
 case *SeqIndex:return index(x.S,x.Idx,"Second parameter of sequence-access expression must be Int, but found ")
 case *SeqTake:return index(x.S,x.N,"Second parameter of sequence-take expression must be Int, but found ")
 case *SeqDrop:return index(x.S,x.N,"Second parameter of sequence-drop expression must be Int, but found ")
 case *SeqContains:
    a,k:=sequence(x.S);if !k{return no,false}
    b,k:=compatible(x.S,x.Elem);if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 case *SeqUpdate:
    a,k:=index(x.S,x.Idx,"Second parameter of sequence-update expression must be of Int type, but found ");if !k{return no,false}
    b,k:=compatible(x.S,x.Elem);if !k{return no,false}
    result:=sourcewriterlist.Concat(a,b)
    c,k:=sourceCheckPureList(x.Elem());if !k{return no,false}
    return sourcewriterlist.Concat(result,c),true
 case *SeqLength:return sequence(x.S)
 }
 return no,false
}
func sourceSeqCheck(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !sourcePureFunctionNodeOwned(e){return no,false}
 var cell *rt.Lazy[[]*ConsistencyError]
 switch x:=e.(type){
 case *RangeSeq:cell=&x.check
 case *SeqAppend:cell=&x.check
 case *SeqIndex:cell=&x.check
 case *SeqTake:cell=&x.check
 case *SeqDrop:cell=&x.check
 case *SeqContains:cell=&x.check
 case *SeqUpdate:cell=&x.check
 case *SeqLength:cell=&x.check
 default:return no,false
 }
 carrier,ok:=e.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=e{return no,false}
 _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceSeqCheckParts(e);if !known{return nil,false}
    base.sourceConcreteCheck=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(base.sourceConcreteCheck,v)})
 return base.sourceConcreteCheck,known
}
