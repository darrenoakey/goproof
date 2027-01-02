// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Tuple2.scala (17–24),
// Gobra ParseTreeTranslator.scala (687–691, 904, 914, 1051–1054,
// 1278–1284), Kiama Comparison.scala (26–44) and Positions.scala
// (96–153). Only the concrete frontend body pair is represented here;
// no general Tuple2/Vector migration or active parser binding.
package frontend

// SourceBodyPair is the actual immutable source Tuple2 object for
// (PBodyParameterInfo, PBlock). Its nonzero allocation has independent
// occurrence identity even when the two component references are equal.
// Position ownership must use this *SourceBodyPair itself, not a
// reconstructed pair or an identity derived from its fields.
type SourceBodyPair struct {
    first *PBodyParameterInfo
    second *PBlock
}

func NewSourceBodyPair(first *PBodyParameterInfo, second *PBlock) *SourceBodyPair {
    return &SourceBodyPair{first:first,second:second}
}

func (p *SourceBodyPair) First() *PBodyParameterInfo { return p.first }
func (p *SourceBodyPair) Second() *PBlock { return p.second }

// SourceBodyPairProduct is the source Product2's two ordered values. It
// returns a fresh native view, not another source tuple or its identity.
// The boolean distinguishes this concrete representation from other types.
func SourceBodyPairProduct(v any) ([]any,bool) {
    p,ok:=v.(*SourceBodyPair)
    if !ok || p==nil { return nil,false }
    return []any{p.first,p.second},true
}

// SameRetainedSourceBodyPairs implements Kiama Comparison.same only for
// the admitted body Tuple2. Scala recursively applies same to tuple
// components; these two concrete source AST classes are reference values.
// This is not Scala case-class == and not the position-map identity key.
func SameRetainedSourceBodyPairs(a,b any) (same,handled bool) {
    left,lok:=a.(*SourceBodyPair)
    right,rok:=b.(*SourceBodyPair)
    if !lok && !rok { return false,false }
    if !lok || !rok { return false,false }
    if left==nil || right==nil { return left==right,true }
    return left.first==right.first && left.second==right.second,true
}
