// Source-only candidate for Gobra's pinned Kiama 2.3.0 attribution.
// Isolated proposal, not part of the Gobra build.
package sourcebase

import (
    "fmt"
    "runtime"
    "sync"
    "weak"
)

// ScopedAttributeCycleError is the native form of Kiama's
// IllegalStateException for recursive evaluation of a cached attribute.
// Keep a typed witness so a recovery boundary does not swallow arbitrary panics.
type ScopedAttributeCycleError struct{ Message string }
func (e ScopedAttributeCycleError) Error() string { return e.Message }

// AttributeNode is a stable separately allocated identity/monitor cell, held by
// its owning Gobra node. Never use a structural key or share this cell on clone.
type AttributeNode struct {
    mu sync.Mutex
    // Keep the separately allocated cell out of Go's tiny allocator so a
    // neighboring live allocation cannot retain its cleanup indefinitely.
    _ [16]byte
}

// AttributeScope belongs to exactly one synchronous evaluation stack.
// Pass unchanged across attribute callbacks, node changes, and package/type
// contexts. A new goroutine starts its own scope; never pass a scope to it.
type AttributeScope struct {
    held map[*AttributeNode]struct{}
    issueRoot scopedTechnicalFrame
    issueCurrent *scopedTechnicalFrame
}

func NewAttributeScope() *AttributeScope {
    return &AttributeScope{held: make(map[*AttributeNode]struct{})}
}

func inAttributeNode[U any](s *AttributeScope, n *AttributeNode, f func() U) U {
    if s == nil || n == nil {
        panic("attribute evaluation requires a scope and a stable node monitor")
    }
    if _, reenter := s.held[n]; reenter {
        return f()
    }
    n.mu.Lock()
    s.held[n] = struct{}{}
    defer func() {
        delete(s.held, n)
        n.mu.Unlock()
    }()
    return f()
}

// WeakAttributeMemo holds values strongly, keys weakly (like Kiama's identity
// memoiser). If a value references its node it may keep the key alive, as in
// Kiama's weakKeys map; this is intentionally not an ephemeron.
type WeakAttributeMemo[U any] struct {
    mu sync.Mutex
    table map[weak.Pointer[AttributeNode]]*scopedCachedValue[U]
}

type weakAttributeCleanup[U any] struct {
    memo weak.Pointer[WeakAttributeMemo[U]]
    key weak.Pointer[AttributeNode]
}

func pruneWeakAttribute[U any](c weakAttributeCleanup[U]) {
    if m := c.memo.Value(); m != nil {
        m.mu.Lock()
        delete(m.table, c.key)
        m.mu.Unlock()
    }
}

// ScopedCachedAttribute requires a node accessor for its concrete receiver.
// The accessor must return that receiver's shared stable monitor cell.
type ScopedCachedAttribute[T, U any] struct {
    Name string
    Node func(T) *AttributeNode
    Compute func(*AttributeScope, T) U
    memo WeakAttributeMemo[U]
}

func (a *ScopedCachedAttribute[T, U]) ApplyIn(s *AttributeScope, t T) U {
    n := a.Node(t)
    defer runtime.KeepAlive(t)
    return inAttributeNode(s, n, func() U {
        key := weak.Make(n)
        m := &a.memo
        m.mu.Lock()
        prior, exists := m.table[key]
        if !exists {
            if m.table == nil {
                m.table = make(map[weak.Pointer[AttributeNode]]*scopedCachedValue[U])
            }
            m.table[key] = nil
        }
        m.mu.Unlock()
        if exists {
            // We already own the node monitor. A nil claim here is a cycle in
            // this scope, not a concurrent caller (which waits on that monitor).
            if prior == nil {
                panic(ScopedAttributeCycleError{Message:fmt.Sprintf("Cycle detected in attribute evaluation '%s' at %v",a.Name,t)})
            }
            s.replayScopedTechnicalIssues(prior.issues)
            return prior.value
        }
        ok := false
        defer func() {
            if !ok {
                m.mu.Lock()
                delete(m.table, key)
                m.mu.Unlock()
            }
        }()
        value, issues := captureScopedTechnicalIssues(s,func() U { return a.Compute(s,t) })
        runtime.AddCleanup(n, pruneWeakAttribute[U], weakAttributeCleanup[U]{weak.Make(m), key})
        m.mu.Lock()
        m.table[key] = &scopedCachedValue[U]{value:value,issues:issues}
        m.mu.Unlock()
        ok = true
        return value
    })
}

// ScopedParamAttribute retains its original node key strongly, unlike
// ScopedCachedAttribute. Normalize must encode Scala's value equality for A.
// An arbitrary Go comparable value (notably a pointer) is not necessarily a
// faithful parameter key, so the call site must supply the mapping.
type ScopedParamAttribute[A, T, U any, K comparable] struct {
    Name string
    Node func(T) *AttributeNode
    Normalize func(A) K
    Compute func(*AttributeScope, A, T) U
    // Optional owner-local key metadata retirement. Called only after this
    // invocation actually removes its incomplete memo entry, outside the
    // table mutex but still under the receiver monitor. Existing nil-hook
    // attributes preserve their original behavior. Normalization must not
    // allocate metadata before a claim; owner computation may do so after
    // the memo installs its incomplete entry.
    AbandonNormalizedKey func(T,K)
    mu sync.Mutex
    table map[struct {
        node *AttributeNode
        arg K
    }]*paramAttributeValue[T, U]
}

type paramAttributeValue[T, U any] struct {
    node T // Java's ParamAttributeKey strongly owns its receiver.
    value U
    issues []ScopedTechnicalEvidence
    done bool // mutable only under the receiver's monitor.
}

func (a *ScopedParamAttribute[A, T, U, K]) ApplyIn(s *AttributeScope, arg A, t T) U {
    n := a.Node(t)
    return inAttributeNode(s, n, func() U {
        key := struct { node *AttributeNode; arg K }{n, a.Normalize(arg)}
        if key.arg != key.arg {
            panic("attribute parameter key must compare equal to itself")
        }
        a.mu.Lock()
        old, exists := a.table[key]
        if !exists {
            if a.table == nil {
                a.table = make(map[struct { node *AttributeNode; arg K }]*paramAttributeValue[T, U])
            }
            old = &paramAttributeValue[T, U]{node: t}
            a.table[key] = old
        }
        a.mu.Unlock()
        if exists {
            if !old.done {
                panic(ScopedAttributeCycleError{Message:fmt.Sprintf("Cycle detected in attribute evaluation '%s' (%v) at %v",a.Name,arg,t)})
            }
            s.replayScopedTechnicalIssues(old.issues)
            return old.value
        }
        defer func() {
            if !old.done {
                a.mu.Lock()
                // This is the invocation which inserted old, not a cache
                // reader or a reentrant cycle. Retire only that exact entry.
                removed:=a.table[key]==old
                if removed { delete(a.table,key) }
                a.mu.Unlock()
                if removed&&a.AbandonNormalizedKey!=nil { a.AbandonNormalizedKey(t,key.arg) }
            }
        }()
        old.value, old.issues = captureScopedTechnicalIssues(s,func() U { return a.Compute(s,arg,t) })
        old.done = true
        return old.value
    })
}
