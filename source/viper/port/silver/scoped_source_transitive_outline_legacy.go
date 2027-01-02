// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala154 actual retained older writer Vector fields.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
func sourceTransitiveOutlineLegacyFields(x *Seqn)(*scopedSourceOutlineSeqnVectors,bool){
 if !scopedSourceOutlineSeqnBound(x){return nil,false}
 o:=x.sourceOutlineVectors
 known:=false
 switch o.site{
 case scopedSourceOutlineGeneratedBody:
    known=scopedSourceOutlineGeneratedBodyAdmitted(x)&&o.declarations.MatchesLocalDecls(x.scopedSeqnDeclarations)
 case scopedSourceOutlineMethodBodyReturnSeqn:known=scopedSourceMethodBodyReturnSeqnBound(x)
 case scopedSourceOutlineMethodBodyInner:known=ScopedSourceMethodBodyInnerAdmitted(x)
 case scopedSourceOutlineMethodBodyBlock:known=scopedSourceDefaultMethodBodyCoreAdmitted(x)
 default:known=scopedSourceOutlineWriterSeqnBound(x)
 }
 if !known{return nil,false}
 for _,s:=range o.statements.values{if !sourcePureFunctionNodeOwned(s){return nil,false}}
 for _,d:=range o.declarations.values{n,k:=d.(Node);if !k||!sourcePureFunctionNodeOwned(n){return nil,false}}
 return o,true
}
func sourceTransitiveOutlineLegacyVector(length int,at func(int)(Node,bool))sourceTransitiveSlot{
 return func(rec sourceTransitiveRec)(SourceDomainSeq[*ConsistencyError],bool){
    var no SourceDomainSeq[*ConsistencyError]
    // Original strict Vector.flatMap on the retained legacy owner.
    // No conversion of its input identity to another Vector. The
    // actual fresh builder result uses the lower canonical Vector0
    // factory capability, not a fabricated input owner.
    var values []*ConsistencyError
    for i:=0;i<length;i++{
       n,k:=at(i);if !k{return no,false}
       v,k:=rec(n);if !k||!v.known(){return no,false}
       if v.list.Known(){v.list.Each(func(e *ConsistencyError){values=append(values,e)})}else{for j:=0;j<v.vector.Len();j++{values=append(values,v.vector.At(j))}}
    }
    out,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*ConsistencyError](),values)
    return SourceDomainSeqVector(out),k
 }
}
