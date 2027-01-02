// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Node.scala:27–31,146–149; PrettyPrinter.scala:29–35,
// 61–82,703–704. Source printer occurrence and actual position store.
package internal

import (
    "sync"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/reporting"
    vpr "gobra-direct/viper/silver"
)

type sourceInternalNodePrinters struct{
    normal *DefaultPrettyPrinter
    short *ShortPrettyPrinter
}
// The source Node companion initializes these two distinct objects in
// order once, not per lazy value. Explicit printer constructors remain
// independent. No printer-wide lock: Field formatting can reenter the
// same default printer during a Type.toString demand.
var sourceInternalPrinters=sync.OnceValue(func()sourceInternalNodePrinters{
    return sourceInternalNodePrinters{normal:NewDefaultPrettyPrinter(),short:NewShortPrettyPrinter()}
})

// The actual Gobra origin produces SourcePosition or null. Scala's
// eager SourcePosition.hashCode is zero; no displayed path key or
// guessed source hash. The already admitted structural path/position
// domain rejects unproved equality rather than substituting identity.
type sourceLayoutPositionBuffer struct{values []positionPair}
type sourceLayoutPositionStore struct{
    mu sync.Mutex
    positions *scalachamp.SourceMutableLookupMap[*vpr.SourcePosition,*sourceLayoutPositionBuffer]
}
func newSourceLayoutPositionStore()*sourceLayoutPositionStore{
    keys,ok:=scalachamp.NewOps(
        func(k *vpr.SourcePosition)(uint32,bool){if k==nil{return 0,true};return uint32(k.HashCode()),true},
        reporting.ScopedSourcePositionEqual,
        func(a,b *vpr.SourcePosition)(bool,bool){return a==b,true},
    )
    if !ok{panic("source printer position key domain unavailable")}
    table,ok:=scalachamp.NewSourceMutableLookupMap[*vpr.SourcePosition,*sourceLayoutPositionBuffer](keys)
    if !ok{panic("source printer position table unavailable")}
    return &sourceLayoutPositionStore{positions:table}
}
// Source HashMap and ListBuffer are unsynchronized. Protect the Go
// container's operations from native data races without holding this
// mutex across rendering/callbacks; single-thread/reentrant source
// order is retained, arbitrary concurrent Scala race behavior is not
// asserted.
func (s *sourceLayoutPositionStore)Clear(){
    s.mu.Lock();defer s.mu.Unlock()
    s.positions.Clear()
}
func (s *sourceLayoutPositionStore)Add(k *vpr.SourcePosition,v positionPair){
    s.mu.Lock();defer s.mu.Unlock()
    buffer,found,known:=s.positions.Get(k)
    if !known{panic("source printer position equality unavailable")}
    if found{
        buffer.values=append(buffer.values,v)
        return
    }
    // Scala case None allocates one ListBuffer(v), then +=.
    buffer=&sourceLayoutPositionBuffer{values:[]positionPair{v}}
    if !s.positions.AddOne(k,buffer){panic("source printer position insertion unavailable")}
}
