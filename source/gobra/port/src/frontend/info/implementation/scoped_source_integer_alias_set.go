// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Gobra TypeIdentity.scala IntT aliases and TypeBounds.scala sealed
// IntegerKind product; Scala 2.13.18 immutable.Set1/2 builder and
// SetOps.subsetOf = this.forall(that). Selected two-value source only.
package implementation

import "gobra-direct/util"

// Exact compact Set1 or Set2 value for this private nonescaping source
// factory use. No generic hash Set, no inferred family from Go maps.
type scopedSourceIntegerKindSet struct{
    first,second util.IntegerKind
    two bool
}
func sourceIntegerKindSet(a,b util.IntegerKind)*scopedSourceIntegerKindSet{
    // Original empty.incl(a), then Set1.incl(b), which tests
    // query b==elem1 and retains the actual Set1 on equal.
    first:=&scopedSourceIntegerKindSet{first:a}
    if util.EqualIntegerKinds(b,a){return first}
    return &scopedSourceIntegerKindSet{first:a,second:b,two:true}
}
func(s *scopedSourceIntegerKindSet) contains(query util.IntegerKind)bool{
    return util.EqualIntegerKinds(query,s.first)||(s.two&&util.EqualIntegerKinds(query,s.second))
}
func(s *scopedSourceIntegerKindSet) subsetOf(other *scopedSourceIntegerKindSet)bool{
    // Actual this.forall(that): Set1 first only, Set2 first and
    // second short-circuit. Target's contains uses query first.
    return other.contains(s.first)&&(!s.two||other.contains(s.second))
}
func scopedSourceIdenticalIntegerKinds(left,right util.IntegerKind)bool{
    if util.EqualIntegerKinds(left,right){return true}
    // Separate actual Set constructions, receiver before target;
    // do not reuse the first receiver if the first subset failed.
    first:=sourceIntegerKindSet(left,right)
    alias:=sourceIntegerKindSet(util.SignedInteger32,util.Rune)
    if first.subsetOf(alias){return true}
    second:=sourceIntegerKindSet(left,right)
    other:=sourceIntegerKindSet(util.UnsignedInteger8,util.Byte)
    return second.subsetOf(other)
}
