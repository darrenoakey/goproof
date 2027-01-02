// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Kiama 2.3.0 Positions.scala (96–153) and
// Memoiser.scala IdentityKeys. The actual body Tuple2 is a weak identity
// key, independently of Comparison.same's component comparison.
package frontend

import "gobra-direct/frontend/sourcebase"

// Marker denotes the actual concrete tuple, not an Option view.
func (*SourceBodyPair) SourceBodyPairPositionKey() {}

type retainedSourceBodyPairDomain struct {
    start,finish retainedPositionTable[SourceBodyPair]
}

func (d *retainedSourceBodyPairDomain) key(k sourcebase.SourceBodyPairPositionKey) *SourceBodyPair {
    p,ok:=k.(*SourceBodyPair)
    if !ok || p==nil { panic(&retainedPositionIdentityUnavailable{}) }
    return p
}
func (d *retainedSourceBodyPairDomain) table(finish bool) *retainedPositionTable[SourceBodyPair] {
    if finish { return &d.finish }
    return &d.start
}
func (d *retainedSourceBodyPairDomain) Get(k sourcebase.SourceBodyPairPositionKey,finish bool) (sourcebase.Position,bool) {
    return d.table(finish).get(d.key(k))
}
func (d *retainedSourceBodyPairDomain) Put(k sourcebase.SourceBodyPairPositionKey,p sourcebase.Position,finish,onlyAbsent bool) {
    d.table(finish).put(d.key(k),p,onlyAbsent)
}
func (d *retainedSourceBodyPairDomain) Remove(k sourcebase.SourceBodyPairPositionKey,finish bool) {
    d.table(finish).remove(d.key(k))
}
func (d *retainedSourceBodyPairDomain) Reset(finish bool) { d.table(finish).reset() }
