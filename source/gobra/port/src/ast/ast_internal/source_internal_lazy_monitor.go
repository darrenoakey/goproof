// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Scala 2.13 lazy-val backing: volatile publication bit fast path,
// synchronized receiver slow path, successful RHS before publication.
// Internal Gobra Node.scala25–31 and Program.scala457,464,599,1228,
// 1259,1271–1272,1375,1443–1446,1469–1470.
package internal

import (
    "sync"
    "sync/atomic"
)

type sourceInternalLazyMonitor struct{mu sync.Mutex}
type sourceInternalLazyPublication[T any] struct{value T}
type sourceInternalLazyCell[T any] struct{
    published atomic.Pointer[sourceInternalLazyPublication[T]]
}

// This owner-specific implementation covers the verified acyclic
// source AST constructor graph. A successful lazy read avoids the
// instance monitor; a slow read serializes all lazy slots on the same
// owner, and panic leaves the cell unpublished. The one actual
// same-owner initializer dependency, NewSliceLit.asArrayLit -> length,
// calls getHeld directly. This is not a generic JVM reentrant monitor
// for arbitrary cycles or external synchronized callers.
func (c *sourceInternalLazyCell[T])get(m *sourceInternalLazyMonitor,rhs func()T)T{
    if p:=c.published.Load();p!=nil{return p.value}
    m.mu.Lock()
    defer m.mu.Unlock()
    return c.getHeld(rhs)
}
// getHeld is private to the slow path and the verified nested
// NewSliceLit.length demand under its owner's held monitor.
func (c *sourceInternalLazyCell[T])getHeld(rhs func()T)T{
    if p:=c.published.Load();p!=nil{return p.value}
    v:=rhs()
    c.published.Store(&sourceInternalLazyPublication[T]{value:v})
    return v
}
