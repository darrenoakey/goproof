package rt

import "sync"

// Set is an immutable set with Scala equality and insertion-order iteration.
type Set[T any] struct{ m Map[T, struct{}] }

func EmptySet[T any]() Set[T] { return Set[T]{} }
func SetOf[T any](xs ...T) Set[T] {
	var s Set[T]
	return s.PlusAll(xs)
}
func (s Set[T]) Len() int          { return s.m.n }
func (s Set[T]) IsEmpty() bool     { return s.m.n == 0 }
func (s Set[T]) NonEmpty() bool    { return s.m.n != 0 }
func (s Set[T]) Contains(x T) bool { return s.m.Contains(x) }
func (s Set[T]) ToSeq() []T        { return s.m.Keys() }

// Subset is Set.subsetOf.
func Subset[T any](a, b Set[T]) bool {
	for _, x := range a.ToSeq() {
		if !b.Contains(x) {
			return false
		}
	}
	return true
}
func (s Set[T]) Plus(x T) Set[T] {
	if s.m.Contains(x) {
		return s
	}
	return Set[T]{s.m.Updated(x, struct{}{})}
}
func (s Set[T]) PlusAll(xs []T) Set[T] {
	for _, x := range xs {
		s = s.Plus(x)
	}
	return s
}
func (s Set[T]) Minus(x T) Set[T]          { return Set[T]{s.m.Removed(x)} }
func (s Set[T]) MinusAll(xs []T) Set[T]    { return Set[T]{s.m.RemovedAll(xs)} }
func (s Set[T]) Union(o Set[T]) Set[T]     { return s.PlusAll(o.ToSeq()) }
func (s Set[T]) Diff(o Set[T]) Set[T]      { return s.Filter(func(x T) bool { return !o.Contains(x) }) }
func (s Set[T]) Intersect(o Set[T]) Set[T] { return s.Filter(o.Contains) }
func (s Set[T]) SubsetOf(o Set[T]) bool    { return s.Forall(o.Contains) }
func (s Set[T]) Filter(p func(T) bool) Set[T] {
	return Set[T]{s.m.Filter(func(x T, _ struct{}) bool { return p(x) })}
}
func (s Set[T]) Exists(p func(T) bool) bool    { return Exists(s.ToSeq(), p) }
func (s Set[T]) Forall(p func(T) bool) bool    { return Forall(s.ToSeq(), p) }
func (s Set[T]) Find(p func(T) bool) Option[T] { return Find(s.ToSeq(), p) }
func (s Set[T]) Foreach(f func(T))             { Foreach(s.ToSeq(), f) }
func (s Set[T]) Map[B any](f func(T) B) Set[B] { return SetOf(Map1(s.ToSeq(), f)...) }
func (s Set[T]) FlatMap[B any](f func(T) []B) Set[B] {
	return SetOf(FlatMap(s.ToSeq(), f)...)
}

// AnySet is implemented by every Set instantiation.
type AnySet interface {
	Len() int
	AnyContains(x any) bool
	AnyElems() []any
}

func (s Set[T]) AnyContains(x any) bool { t, ok := x.(T); return ok && s.Contains(t) }
func (s Set[T]) AnyElems() []any        { return Up[any](s.ToSeq()) }
func (s Set[T]) Equals(other any) bool {
	o, ok := other.(AnySet)
	return ok && o.Len() == s.Len() && s.Forall(func(x T) bool { return o.AnyContains(x) })
}
func (s Set[T]) HashCode() int32 { return s.m.HashCode() }
func (s Set[T]) String() string  { return MkString(s.ToSeq(), "Set(", ", ", ")") }

// UpSet is an explicit widening for Set.
func UpSet[B, A any](s Set[A]) Set[B] { return SetOf(Up[B](s.ToSeq())...) }
func CastSet[T any](a any) Set[T] {
	if s, ok := a.(Set[T]); ok {
		return s
	}
	s, ok := a.(AnySet)
	if !ok {
		panic(NewClassCastException("not a Set: " + Str(a)))
	}
	return SetOf(CastSeq[T](s.AnyElems())...)
}

// MutSet is a mutable (insertion-ordered) set.
type MutSet[T any] struct{ s Set[T] }

func NewMutSet[T any](xs ...T) *MutSet[T] { return &MutSet[T]{SetOf(xs...)} }

// Add reports whether x was newly added.
func (m *MutSet[T]) Add(x T) bool {
	n := m.s.Len()
	m.s = m.s.Plus(x)
	return m.s.Len() != n
}
func (m *MutSet[T]) AddAll(xs []T) { m.s = m.s.PlusAll(xs) }
func (m *MutSet[T]) Remove(x T) bool {
	n := m.s.Len()
	m.s = m.s.Minus(x)
	return m.s.Len() != n
}
func (m *MutSet[T]) Contains(x T) bool { return m.s.Contains(x) }
func (m *MutSet[T]) Len() int          { return m.s.Len() }
func (m *MutSet[T]) IsEmpty() bool     { return m.s.IsEmpty() }
func (m *MutSet[T]) NonEmpty() bool    { return m.s.NonEmpty() }
func (m *MutSet[T]) Clear()            { m.s = Set[T]{} }
func (m *MutSet[T]) ToSeq() []T        { return m.s.ToSeq() }
func (m *MutSet[T]) ToSet() Set[T]     { return m.s }
func (m *MutSet[T]) Equals(o any) bool { x, ok := o.(*MutSet[T]); return ok && m.s.Equals(x.s) }
func (m *MutSet[T]) HashCode() int32   { return m.s.HashCode() }
func (m *MutSet[T]) String() string    { return "Hash" + m.s.String() }

// SyncMap is ConcurrentHashMap / TrieMap.
type SyncMap[K, V any] struct {
	mu sync.Mutex
	m  Map[K, V]
}

func NewSyncMap[K, V any]() *SyncMap[K, V] { return &SyncMap[K, V]{} }

// ToMap returns an immutable snapshot; use it for all read-only operations.
func (s *SyncMap[K, V]) ToMap() Map[K, V] {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.m
}
func (s *SyncMap[K, V]) Lookup(k K) (V, bool) { return s.ToMap().Lookup(k) }
func (s *SyncMap[K, V]) Get(k K) Option[V]    { return s.ToMap().Get(k) }
func (s *SyncMap[K, V]) Contains(k K) bool    { return s.ToMap().Contains(k) }
func (s *SyncMap[K, V]) Len() int             { return s.ToMap().Len() }
func (s *SyncMap[K, V]) Put(k K, v V) Option[V] {
	s.mu.Lock()
	defer s.mu.Unlock()
	old := s.m.Get(k)
	s.m = s.m.Updated(k, v)
	return old
}
func (s *SyncMap[K, V]) PutIfAbsent(k K, v V) Option[V] {
	s.mu.Lock()
	defer s.mu.Unlock()
	old := s.m.Get(k)
	if !old.ok {
		s.m = s.m.Updated(k, v)
	}
	return old
}

// GetOrElseUpdate may evaluate f more than once under contention, like TrieMap.
func (s *SyncMap[K, V]) GetOrElseUpdate(k K, f func() V) V {
	if v, ok := s.Lookup(k); ok {
		return v
	}
	v := f()
	if old, ok := s.PutIfAbsent(k, v).Unpack(); ok {
		return old
	}
	return v
}
func (s *SyncMap[K, V]) Remove(k K) Option[V] {
	s.mu.Lock()
	defer s.mu.Unlock()
	old := s.m.Get(k)
	s.m = s.m.Removed(k)
	return old
}
func (s *SyncMap[K, V]) Clear() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.m = Map[K, V]{}
}
