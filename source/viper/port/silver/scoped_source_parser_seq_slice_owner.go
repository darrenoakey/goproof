// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1316–1328 original marked SeqSlice fields and Options,
// FastParser505–518 actual source suffix Option demands.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceParserSeqSliceOwner struct{
    self *PSeqSlice
    seq PExp
    l,d,r *PReserved
    s,e sourceoption.Option[PExp]
    element *PDomainType
    nativeExtra rt.Set[*PDomainType]
}
func sourceNewPSeqSlice(seq PExp,l *PReserved,s sourceoption.Option[PExp],d *PReserved,e sourceoption.Option[PExp],r *PReserved,pos Pos)*PSeqSlice{
    if !s.Known()||!e.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source SeqSlice Options"})}
    x:=&PSeqSlice{seq:seq,l:l,s:sourcePDelimitedProjection(s),d:d,e:sourcePDelimitedProjection(e),r:r}
    x.InitPExp(x,pos);x.InitPOpApp()
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    x.elementType=sourceParserTypeVar("#E")
    // Original extra Set before actual Option.toSeq args and signatures.
    extra,raw,known:=sourceParserAccessExtra(x.elementType);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source SeqSlice extra"})}
    args,known:=sourceParserSeqSliceArgs(seq,s,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source SeqSlice args"})}
    sig,known:=sourceParserSeqSliceSignatures(x.elementType,s,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source SeqSlice signatures"})}
    x.signatures=sig.Values()
    owner:=&sourceParserSeqSliceOwner{x,seq,l,d,r,s,e,x.elementType,raw}
    x.sourceOp=&sourceParserOpOwner{self:x,mixin:&x.POpAppMixin,op:l,kind:19,args:args,signatures:sig,extra:extra,deque:deque,native:x.typeSubstitutions_,slice:owner}
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source SeqSlice owner"})}
    return x
}
func sourceParserSeqSliceFields(x *PSeqSlice,o *sourceParserOpOwner)bool{
    s:=o.slice
    if s==nil||s.self!=x||s.seq!=x.seq||s.l!=x.l||s.d!=x.d||s.r!=x.r||s.element!=x.elementType||!sourcePDelimitedOptionMatches(x.s,s.s)||!sourcePDelimitedOptionMatches(x.e,s.e){return false}
    if !sourcePNodeOwned(s.l)||s.l.Rs()!=LBracketObj||!sourcePNodeOwned(s.d)||s.d.Rs()!=DotDot||!sourcePNodeOwned(s.r)||s.r.Rs()!=RBracketObj||!sourceProgramListMatches(o.signatures,x.signatures){return false}
    if _,known:=sourceParserNullaryDomain(s.element);!known||!s.element.IsTypeVar()||!o.extra.Valid()||o.extra.Len()!=1||s.nativeExtra.Len()!=1{return false}
    return o.extra.Each(func(t *PDomainType)bool{return t==s.element})
}
func sourceParserIndexSliceSuffix(b *FastParserBase)fastparse.P[IndexSuffixFunc]{
    if b.sourceParserMode{
        dot:=b.reservedSym(DotDot)
        option:=fastparse.Map(fastparse.Opt(b.Exp()),sourceParserOption[PExp])
        return fastparse.Map(fastparse.Seq2(dot,option),func(t rt.Tuple2[*PReserved,sourceoption.Option[PExp]])IndexSuffixFunc{
            return func(l *PReserved,n PExp,r *PReserved)PosFunc[*SuffixedExpressionGenerator[PExp]]{
                return func(pos Pos)*SuffixedExpressionGenerator[PExp]{
                    return fpGen(pos,func(e PExp,p Pos)PExp{
                        return sourceNewPSeqSlice(e,l,sourceoption.Some(n),t.F1,t.F2,r,p)
                    })
                }
            }
        })
    }
    return fastparse.Map(fastparse.Seq2(b.reservedSym(DotDot),fastparse.Opt(b.Exp())),func(t rt.Tuple2[*PReserved,rt.Option[PExp]])IndexSuffixFunc{
        return func(l *PReserved,n PExp,r *PReserved)PosFunc[*SuffixedExpressionGenerator[PExp]]{
            return func(pos Pos)*SuffixedExpressionGenerator[PExp]{
                return fpGen(pos,func(e PExp,p Pos)PExp{return NewPSeqSlice(e,l,rt.Some(n),t.F1,t.F2,r,p)})
            }
        }
    })
}
