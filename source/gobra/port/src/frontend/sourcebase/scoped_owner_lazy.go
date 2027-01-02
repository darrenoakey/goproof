// Package sourcebase. Scoped owner lazy values are distinct from attributed
// node memoisation: a reentrant initializer executes again, and a panic is
// not marked as initialized, matching Scala's synchronized lazy-val backing.
package sourcebase

import "sync/atomic"

type ScopedOwnerLazy[T any] struct {
	monitor *AttributeNode
	compute func(*AttributeScope) T
	// A non-nil published record is the ready bit and its complete payload.
	// A record is immutable after publication, including its evidence slice.
	published atomic.Pointer[scopedCachedValue[T]]
}
func NewScopedOwnerLazy[T any](monitor *AttributeNode, compute func(*AttributeScope) T) *ScopedOwnerLazy[T] {
	return &ScopedOwnerLazy[T]{monitor:monitor,compute:compute}
}
func (l *ScopedOwnerLazy[T]) ValueIn(s *AttributeScope) T {
	if l==nil || s==nil || s.held==nil || l.monitor==nil {
		panic("attribute evaluation requires a scope and a stable node monitor")
	}
	// The initialized accessor reads the published value without taking the
	// shared owner monitor, as in Scala's volatile bitmap fast path.
	result:=l.published.Load()
	if result==nil {
		// The synchronized slow path rechecks readiness. Same-scope reentry
		// before a successful publication computes the RHS again.
		inAttributeNode(s,l.monitor,func() struct{} {
			if l.published.Load()==nil {
				value,issues:=captureScopedTechnicalIssues(s,func() T { return l.compute(s) })
				l.published.Store(&scopedCachedValue[T]{value:value,issues:issues})
			}
			return struct{}{}
		})
		result=l.published.Load()
	}
	s.replayScopedTechnicalIssues(result.issues)
	return result.value
}
