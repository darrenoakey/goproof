// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual GhostMemberTyping.scala299–305 fresh source Tuple4 and mapped
// Vector in Right; Errors.scala16–42 retains the original Vector or Vector0.
package implementation
import(
    ast "gobra-direct/ast/frontend"
    inf "gobra-direct/frontend/info"
    "gobra-direct/util"
)
type sourceMissingProofTuple struct{fields inf.MissingImplProof}
type SourceMissingProofVector struct{source util.SourceWriterEffectVector[*sourceMissingProofTuple]}
func sourceMissingProofMapped(tuples []*sourceMissingProofTuple)SourceMissingProofVector{
    return SourceMissingProofVector{source:util.SourceWriterVectorFromMappedResult(ast.SourceCanonicalVector0Reference(),tuples)}
}
func(v SourceMissingProofVector)known()bool{return util.SourceWriterVectorOwnedBy(v.source,ast.SourceCanonicalVector0Reference())}
func(v SourceMissingProofVector)Len()int{
    if !v.known(){panic(scopedReceiverCollectionUnavailable{stage:"source missing proofs Vector"})}
    return v.source.Len()
}
// Actual Tuple4 extractor projects fields of the retained tuple occurrence,
// not a second Tuple4 constructor. No raw private tuple escapes.
func(v SourceMissingProofVector)At(i int)inf.MissingImplProof{
    if !v.known(){panic(scopedReceiverCollectionUnavailable{stage:"source missing proofs Vector"})}
    return v.source.At(i).fields
}
