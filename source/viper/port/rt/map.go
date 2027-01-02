package rt

import "slices"

// Map is an immutable map with Scala key equality: a persistent hash trie.
// Iteration follows insertion order; Scala does the same up to four entries
// and leaves larger maps unspecified.
type Map[K, V any] struct {
	root *trie[K, V]
	n    int
	next uint64
}

type entry[K, V any] struct {
	k   K
	v   V
	seq uint64
}

type trie[K, V any] struct {
	kids   [16]*trie[K, V]
	bucket []entry[K, V] // only at depth trieDepth
}

const trieDepth = 8 // 8 * 4 bits = the full 32-bit hash

// AnyMap is implemented by every Map instantiation.
type AnyMap interface {
	Len() int
	AnyLookup(k any) (any, bool)
	AnyEntries() []Tuple2[any, any]
}

func spread(h int32) uint32 {
	u := uint32(h)
	return u ^ u>>16
}

func (t *trie[K, V]) with(h uint32, depth int, k K, v V, seq uint64) (*trie[K, V], bool) {
	c := &trie[K, V]{}
	if t != nil {
		*c = *t
	}
	if depth == trieDepth {
		c.bucket = slices.Clone(c.bucket)
		for i := range c.bucket {
			if Equal(c.bucket[i].k, k) {
				c.bucket[i].v = v
				return c, false
			}
		}
		c.bucket = append(c.bucket, entry[K, V]{k, v, seq})
		return c, true
	}
	i := h & 15
	kid, added := c.kids[i].with(h>>4, depth+1, k, v, seq)
	c.kids[i] = kid
	return c, added
}

// without returns nil once a subtree is empty.
func (t *trie[K, V]) without(h uint32, depth int, k K) *trie[K, V] {
	c := *t
	if depth == trieDepth {
		c.bucket = nil
		for _, e := range t.bucket {
			if !Equal(e.k, k) {
				c.bucket = append(c.bucket, e)
			}
		}
		if len(c.bucket) == 0 {
			return nil
		}
		return &c
	}
	i := h & 15
	c.kids[i] = t.kids[i].without(h>>4, depth+1, k)
	for _, kid := range c.kids {
		if kid != nil {
			return &c
		}
	}
	return nil
}

func (t *trie[K, V]) collect(out []entry[K, V]) []entry[K, V] {
	if t == nil {
		return out
	}
	out = append(out, t.bucket...)
	for _, kid := range t.kids {
		out = kid.collect(out)
	}
	return out
}

func EmptyMap[K, V any]() Map[K, V] { return Map[K, V]{} }

// MapOf is Map(a -> b, ...) and toMap: later duplicates win.
func MapOf[K, V any](es ...Tuple2[K, V]) Map[K, V] {
	var m Map[K, V]
	for _, e := range es {
		m = m.Updated(e.F1, e.F2)
	}
	return m
}

func (m Map[K, V]) entries() []entry[K, V] {
	es := m.root.collect(make([]entry[K, V], 0, m.n))
	slices.SortFunc(es, func(a, b entry[K, V]) int {
		if a.seq < b.seq {
			return -1
		}
		return 1
	})
	return es
}

func (m Map[K, V]) Len() int       { return m.n }
func (m Map[K, V]) IsEmpty() bool  { return m.n == 0 }
func (m Map[K, V]) NonEmpty() bool { return m.n != 0 }

// Lookup returns the value and whether the key is present.
func (m Map[K, V]) Lookup(k K) (v V, ok bool) {
	if m.root == nil {
		return
	}
	t, h := m.root, spread(Hash(k))
	for range trieDepth {
		if t = t.kids[h&15]; t == nil {
			return
		}
		h >>= 4
	}
	for _, e := range t.bucket {
		if Equal(e.k, k) {
			return e.v, true
		}
	}
	return
}

// Get is Scala's m.get(k).
func (m Map[K, V]) Get(k K) Option[V] {
	if v, ok := m.Lookup(k); ok {
		return Some(v)
	}
	return None[V]()
}

// Apply is Scala's m(k).
func (m Map[K, V]) Apply(k K) V {
	v, ok := m.Lookup(k)
	if !ok {
		panic(NewNoSuchElementException("key not found: " + Str(k)))
	}
	return v
}
func (m Map[K, V]) GetOrElse(k K, f func() V) V {
	if v, ok := m.Lookup(k); ok {
		return v
	}
	return f()
}
func (m Map[K, V]) Contains(k K) bool { _, ok := m.Lookup(k); return ok }

// Updated is m + (k -> v).
func (m Map[K, V]) Updated(k K, v V) Map[K, V] {
	root, added := m.root.with(spread(Hash(k)), 0, k, v, m.next)
	n := m.n
	if added {
		n++
	}
	return Map[K, V]{root, n, m.next + 1}
}

// Removed is m - k.
func (m Map[K, V]) Removed(k K) Map[K, V] {
	if !m.Contains(k) {
		return m
	}
	return Map[K, V]{m.root.without(spread(Hash(k)), 0, k), m.n - 1, m.next}
}

// RemovedAll is m -- ks.
func (m Map[K, V]) RemovedAll(ks []K) Map[K, V] {
	for _, k := range ks {
		m = m.Removed(k)
	}
	return m
}

// PlusPlus is m ++ o.
func (m Map[K, V]) PlusPlus(o Map[K, V]) Map[K, V] {
	for _, e := range o.entries() {
		m = m.Updated(e.k, e.v)
	}
	return m
}
func (m Map[K, V]) Entries() []Tuple2[K, V] { // toSeq
	out := make([]Tuple2[K, V], 0, m.n)
	for _, e := range m.entries() {
		out = append(out, T2(e.k, e.v))
	}
	return out
}
func (m Map[K, V]) Keys() []K {
	out := make([]K, 0, m.n)
	for _, e := range m.entries() {
		out = append(out, e.k)
	}
	return out
}
func (m Map[K, V]) Values() []V {
	out := make([]V, 0, m.n)
	for _, e := range m.entries() {
		out = append(out, e.v)
	}
	return out
}
func (m Map[K, V]) KeySet() Set[K] { return SetOf(m.Keys()...) }
func (m Map[K, V]) Foreach(f func(K, V)) {
	for _, e := range m.entries() {
		f(e.k, e.v)
	}
}
func (m Map[K, V]) MapValues[W any](f func(V) W) Map[K, W] {
	var out Map[K, W]
	for _, e := range m.entries() {
		out = out.Updated(e.k, f(e.v))
	}
	return out
}
func (m Map[K, V]) Filter(p func(K, V) bool) Map[K, V] {
	for _, e := range m.entries() {
		if !p(e.k, e.v) {
			m = m.Removed(e.k)
		}
	}
	return m
}
func (m Map[K, V]) Find(p func(K, V) bool) Option[Tuple2[K, V]] {
	for _, e := range m.entries() {
		if p(e.k, e.v) {
			return Some(T2(e.k, e.v))
		}
	}
	return None[Tuple2[K, V]]()
}
func (m Map[K, V]) Exists(p func(K, V) bool) bool { return m.Find(p).IsDefined() }
func (m Map[K, V]) Forall(p func(K, V) bool) bool {
	return !m.Exists(func(k K, v V) bool { return !p(k, v) })
}
func (m Map[K, V]) AnyLookup(k any) (any, bool) {
	kk, ok := k.(K)
	if !ok {
		return nil, false
	}
	return m.Lookup(kk)
}
func (m Map[K, V]) AnyEntries() []Tuple2[any, any] {
	out := make([]Tuple2[any, any], 0, m.n)
	for _, e := range m.entries() {
		out = append(out, T2[any, any](e.k, e.v))
	}
	return out
}
func (m Map[K, V]) Equals(other any) bool {
	o, ok := other.(AnyMap)
	return ok && o.Len() == m.n && m.Forall(func(k K, v V) bool {
		w, ok := o.AnyLookup(k)
		return ok && Equal(v, w)
	})
}
func (m Map[K, V]) HashCode() int32 {
	h := int32(m.n)
	for _, e := range m.root.collect(nil) {
		h += Hash(e.k) ^ Hash(e.v)*31
	}
	return h
}
func (m Map[K, V]) String() string {
	ss := make([]string, 0, m.n)
	for _, e := range m.entries() {
		ss = append(ss, Str(e.k)+" -> "+Str(e.v))
	}
	return MkString(ss, "Map(", ", ", ")")
}

// UpMap is covariance for Map values.
func UpMap[W, K, V any](m Map[K, V]) Map[K, W] {
	return m.MapValues(func(v V) W { return As[W](v) })
}

// MutMap is a mutable (insertion-ordered) map. Like Scala's it is not
// synchronised; see SyncMap for ConcurrentHashMap/TrieMap.
type MutMap[K, V any] struct{ m Map[K, V] }

func NewMutMap[K, V any](es ...Tuple2[K, V]) *MutMap[K, V] {
	return &MutMap[K, V]{MapOf(es...)}
}
func (m *MutMap[K, V]) Len() int                    { return m.m.n }
func (m *MutMap[K, V]) IsEmpty() bool               { return m.m.n == 0 }
func (m *MutMap[K, V]) NonEmpty() bool              { return m.m.n != 0 }
func (m *MutMap[K, V]) Lookup(k K) (V, bool)        { return m.m.Lookup(k) }
func (m *MutMap[K, V]) Get(k K) Option[V]           { return m.m.Get(k) }
func (m *MutMap[K, V]) Apply(k K) V                 { return m.m.Apply(k) }
func (m *MutMap[K, V]) GetOrElse(k K, f func() V) V { return m.m.GetOrElse(k, f) }
func (m *MutMap[K, V]) Contains(k K) bool           { return m.m.Contains(k) }
func (m *MutMap[K, V]) Entries() []Tuple2[K, V]     { return m.m.Entries() }
func (m *MutMap[K, V]) Keys() []K                   { return m.m.Keys() }
func (m *MutMap[K, V]) Values() []V                 { return m.m.Values() }
func (m *MutMap[K, V]) KeySet() Set[K]              { return m.m.KeySet() }
func (m *MutMap[K, V]) Foreach(f func(K, V))        { m.m.Foreach(f) }
func (m *MutMap[K, V]) ToMap() Map[K, V]            { return m.m }
func (m *MutMap[K, V]) Clear()                      { m.m = Map[K, V]{} }
func (m *MutMap[K, V]) Clone() *MutMap[K, V]        { return &MutMap[K, V]{m.m} }
func (m *MutMap[K, V]) Equals(o any) bool           { x, ok := o.(*MutMap[K, V]); return ok && m.m.Equals(x.m) }
func (m *MutMap[K, V]) HashCode() int32             { return m.m.HashCode() }
func (m *MutMap[K, V]) String() string              { return "Hash" + m.m.String() }

// Put stores v and returns the previous value.
func (m *MutMap[K, V]) Put(k K, v V) Option[V] {
	old := m.m.Get(k)
	m.m = m.m.Updated(k, v)
	return old
}
func (m *MutMap[K, V]) PutAll(es []Tuple2[K, V]) { // ++=
	for _, e := range es {
		m.m = m.m.Updated(e.F1, e.F2)
	}
}
func (m *MutMap[K, V]) Remove(k K) Option[V] {
	old := m.m.Get(k)
	m.m = m.m.Removed(k)
	return old
}
func (m *MutMap[K, V]) GetOrElseUpdate(k K, f func() V) V {
	if v, ok := m.m.Lookup(k); ok {
		return v
	}
	v := f()
	m.m = m.m.Updated(k, v)
	return v
}
func (m *MutMap[K, V]) FilterInPlace(p func(K, V) bool) { m.m = m.m.Filter(p) }
