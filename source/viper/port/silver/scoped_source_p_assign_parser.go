// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser.scala804–812 and ParseAstKeyword.scala62–67/119
// actual selected PAssign parser and retained source Options.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourcePDelimitedLength[T,D any](x *PDelimited[T,D])(int,bool){
    o,k:=sourcePDelimitedFields(x);if !k{return 0,false}
    // Original first.map(_ => 1 + inner.length).getOrElse(0).
    mapped:=sourceoption.None[int]()
    if o.first.IsDefined(){_=o.first.Get();mapped=sourceoption.Some(1+o.inner.Len())}
    if mapped.IsEmpty(){return 0,true}
    return mapped.Get(),true
}
func sourcePDelimitedHead[T,D any](x *PDelimited[T,D])(T,bool){
    var no T
    o,k:=sourcePDelimitedFields(x);if !k{return no,false}
    return o.first.Get(),true
}
func sourceNewPAssignment(targets *PDelimited[PAssignTarget,*PReserved],op sourceoption.Option[*PReserved],rhs PExp,pos Pos)*PAssign{
    p:=NewPAssign(targets,sourcePDelimitedProjection(op),rhs,pos)
    p.sourceAssignment=&sourcePAssignmentOwner{p,targets,op,rhs}
    if _,known:=sourcePAssignmentFields(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAssign constructor"})}
    return p
}
type sourcePAssignRight struct{op sourceoption.Option[*PReserved];rhs PExp}
func sourceParserAssign(b *FastParserBase)fastparse.P[*PAssign]{
    type parts=rt.Tuple2[*PDelimited[PAssignTarget,*PReserved],sourceoption.Option[*sourcePAssignRight]]
    return b.posRule("assign",func()fastparse.P[PosFunc[*PAssign]]{
        targets:=b.commaDelimited(b.AssignTarget(),1)
        op:=fastparse.Map(b.reservedSym(Assign),func(v *PReserved)sourceoption.Option[*PReserved]{return sourceoption.Some(v)})
        right:=fastparse.Map(fpLw(fastparse.Seq2(op,b.Exp())),func(v rt.Tuple2[sourceoption.Option[*PReserved],PExp])*sourcePAssignRight{
            return &sourcePAssignRight{v.F1,v.F2}
        })
        both:=fastparse.Seq2NW(targets,fastparse.Map(fastparse.Opt(right),sourceParserOption[*sourcePAssignRight]))
        filtered:=fastparse.Filter(both,func(a parts)bool{
            // Original Option guard first, otherwise length before
            // short-circuit head class test.
            if a.F2.IsDefined(){return true}
            length,k:=sourcePDelimitedLength(a.F1);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAssign target length"})}
            if length!=1{return false}
            head,k:=sourcePDelimitedHead(a.F1);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAssign target head"})}
            _,field:=head.(*PFieldAccess)
            return !field
        })
        return fastparse.Map(filtered,func(a parts)PosFunc[*PAssign]{
            var targets *PDelimited[PAssignTarget,*PReserved]
            var op sourceoption.Option[*PReserved]
            var rhs PExp
            if a.F2.IsDefined(){
                // Original curried PAssign first-list argument capture,
                // separate original .get for op and rhs.
                targets=a.F1
                op=a.F2.Get().op
                rhs=a.F2.Get().rhs
            }else{
                // Actual fresh PDelimited.empty before None and head.
                targets=newSourcePDelimited(sourceoption.None[PAssignTarget](),sourcewriterlist.Nil[*sourcePDelimitedPair[PAssignTarget,*PReserved]](),sourceoption.None[*PReserved](),rt.T2[Position,Position](NoPosition,NoPosition))
                op=sourceoption.None[*PReserved]()
                head,k:=sourcePDelimitedHead(a.F1);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAssign empty-target rhs"})}
                rhs=rt.As[PExp](head)
            }
            return func(pos Pos)*PAssign{return sourceNewPAssignment(targets,op,rhs,pos)}
        })
    })
}
