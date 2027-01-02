package rt

import (
	"cmp"
	"slices"
	"sort"
	"strings"
)

// Up is Seq covariance.
func Up[B, A any](xs []A) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = As[B](x)
	}
	return out
}
func Append[T any](xs []T, ys ...T) []T { // xs :+ y
	return append(append(make([]T, 0, len(xs)+len(ys)), xs...), ys...)
}
func Prepend[T any](y T, xs []T) []T { // y +: xs, y :: xs
	return append(append(make([]T, 0, len(xs)+1), y), xs...)
}
func Concat[T any](xss ...[]T) []T { return Flatten(xss) } // a ++ b ++ c
func Flatten[T any](xss [][]T) []T {
	var out []T
	for _, xs := range xss {
		out = append(out, xs...)
	}
	return out
}
func FlattenOptions[T any](xs []Option[T]) []T {
	var out []T
	for _, x := range xs {
		if x.ok {
			out = append(out, x.v)
		}
	}
	return out
}
func Map1[A, B any](xs []A, f func(A) B) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = f(x)
	}
	return out
}
func FlatMap[A, B any](xs []A, f func(A) []B) []B {
	var out []B
	for _, x := range xs {
		out = append(out, f(x)...)
	}
	return out
}
func Filter[T any](xs []T, p func(T) bool) []T {
	var out []T
	for _, x := range xs {
		if p(x) {
			out = append(out, x)
		}
	}
	return out
}
func FilterNot[T any](xs []T, p func(T) bool) []T {
	return Filter(xs, func(x T) bool { return !p(x) })
}
func Partition[T any](xs []T, p func(T) bool) (yes, no []T) {
	for _, x := range xs {
		if p(x) {
			yes = append(yes, x)
		} else {
			no = append(no, x)
		}
	}
	return
}
func Collect[A, B any](xs []A, f PF[A, B]) []B {
	var out []B
	for _, x := range xs {
		if b, ok := f(x); ok {
			out = append(out, b)
		}
	}
	return out
}
func CollectFirst[A, B any](xs []A, f PF[A, B]) Option[B] {
	for _, x := range xs {
		if b, ok := f(x); ok {
			return Some(b)
		}
	}
	return None[B]()
}

// CollectType is `collect { case x: B => x }`.
func CollectType[B, A any](xs []A) []B {
	var out []B
	for _, x := range xs {
		if b, ok := any(x).(B); ok {
			out = append(out, b)
		}
	}
	return out
}
func FoldLeft[A, B any](xs []A, z B, f func(B, A) B) B {
	for _, x := range xs {
		z = f(z, x)
	}
	return z
}
func FoldRight[A, B any](xs []A, z B, f func(A, B) B) B {
	for i := len(xs) - 1; i >= 0; i-- {
		z = f(xs[i], z)
	}
	return z
}
func ReduceLeft[T any](xs []T, f func(T, T) T) T {
	if len(xs) == 0 {
		panic(NewIllegalArgumentException("empty.reduceLeft"))
	}
	return FoldLeft(xs[1:], xs[0], f)
}
func ReduceRight[T any](xs []T, f func(T, T) T) T {
	if len(xs) == 0 {
		panic(NewIllegalArgumentException("empty.reduceRight"))
	}
	return FoldRight(xs[:len(xs)-1], xs[len(xs)-1], f)
}
func Foreach[T any](xs []T, f func(T)) {
	for _, x := range xs {
		f(x)
	}
}
func Exists[T any](xs []T, p func(T) bool) bool { return slices.ContainsFunc(xs, p) }
func Forall[T any](xs []T, p func(T) bool) bool {
	return !slices.ContainsFunc(xs, func(x T) bool { return !p(x) })
}
func Count[T any](xs []T, p func(T) bool) int { return len(Filter(xs, p)) }
func Find[T any](xs []T, p func(T) bool) Option[T] {
	if i := slices.IndexFunc(xs, p); i >= 0 {
		return Some(xs[i])
	}
	return None[T]()
}
func Contains[T any](xs []T, y T) bool { return IndexOf(xs, y) >= 0 }
func IndexOf[T any](xs []T, y T) int {
	return slices.IndexFunc(xs, func(x T) bool { return Equal(x, y) })
}
func IndexWhere[T any](xs []T, p func(T) bool) int { return slices.IndexFunc(xs, p) }
func Head[T any](xs []T) T {
	if len(xs) == 0 {
		panic(NewNoSuchElementException("head of empty list"))
	}
	return xs[0]
}
func HeadOption[T any](xs []T) Option[T] {
	if len(xs) == 0 {
		return None[T]()
	}
	return Some(xs[0])
}
func Tail[T any](xs []T) []T {
	if len(xs) == 0 {
		panic(NewNoSuchElementException("tail of empty list"))
	}
	return xs[1:len(xs):len(xs)]
}
func Last[T any](xs []T) T {
	if len(xs) == 0 {
		panic(NewNoSuchElementException("last of empty list"))
	}
	return xs[len(xs)-1]
}
func LastOption[T any](xs []T) Option[T] {
	if len(xs) == 0 {
		return None[T]()
	}
	return Some(xs[len(xs)-1])
}
func Init[T any](xs []T) []T {
	if len(xs) == 0 {
		panic(NewNoSuchElementException("init of empty list"))
	}
	return xs[: len(xs)-1 : len(xs)-1]
}
func Take[T any](xs []T, n int) []T {
	n = max(0, min(n, len(xs)))
	return xs[:n:n]
}
func Drop[T any](xs []T, n int) []T      { return xs[max(0, min(n, len(xs))):len(xs):len(xs)] }
func TakeRight[T any](xs []T, n int) []T { return Drop(xs, len(xs)-n) }
func DropRight[T any](xs []T, n int) []T { return Take(xs, len(xs)-n) }
func TakeWhile[T any](xs []T, p func(T) bool) []T {
	for i, x := range xs {
		if !p(x) {
			return xs[:i:i]
		}
	}
	return xs
}
func DropWhile[T any](xs []T, p func(T) bool) []T { return Drop(xs, len(TakeWhile(xs, p))) }
func Span[T any](xs []T, p func(T) bool) ([]T, []T) {
	n := len(TakeWhile(xs, p))
	return Take(xs, n), Drop(xs, n)
}
func Reverse[T any](xs []T) []T {
	out := slices.Clone(xs)
	slices.Reverse(out)
	return out
}
func Zip[A, B any](xs []A, ys []B) []Tuple2[A, B] {
	out := make([]Tuple2[A, B], min(len(xs), len(ys)))
	for i := range out {
		out[i] = T2(xs[i], ys[i])
	}
	return out
}
func ZipWithIndex[A any](xs []A) []Tuple2[A, int] {
	out := make([]Tuple2[A, int], len(xs))
	for i, x := range xs {
		out[i] = T2(x, i)
	}
	return out
}
func Unzip[A, B any](xs []Tuple2[A, B]) ([]A, []B) {
	as, bs := make([]A, len(xs)), make([]B, len(xs))
	for i, x := range xs {
		as[i], bs[i] = x.F1, x.F2
	}
	return as, bs
}
func Distinct[T any](xs []T) []T { return SetOf(xs...).ToSeq() }
func DistinctBy[T, K any](xs []T, f func(T) K) []T {
	seen := NewMutSet[K]()
	var out []T
	for _, x := range xs {
		if seen.Add(f(x)) {
			out = append(out, x)
		}
	}
	return out
}

// Diff is Scala's multiset difference.
func Diff[T any](xs, ys []T) []T {
	left := slices.Clone(ys)
	var out []T
	for _, x := range xs {
		if i := IndexOf(left, x); i >= 0 {
			left = slices.Delete(left, i, i+1)
		} else {
			out = append(out, x)
		}
	}
	return out
}
func SortBy[T any, K cmp.Ordered](xs []T, f func(T) K) []T {
	return SortWith(xs, func(a, b T) bool { return f(a) < f(b) })
}
func SortWith[T any](xs []T, less func(a, b T) bool) []T {
	out := slices.Clone(xs)
	sort.SliceStable(out, func(i, j int) bool { return less(out[i], out[j]) })
	return out
}
func Range(from, until int) []int { // from until until
	var out []int
	for i := from; i < until; i++ {
		out = append(out, i)
	}
	return out
}
func Fill[T any](n int, f func() T) []T {
	var out []T
	for i := 0; i < n; i++ {
		out = append(out, f())
	}
	return out
}
func Updated[T any](xs []T, i int, x T) []T {
	out := slices.Clone(xs)
	out[i] = x
	return out
}
func Combinations2[T any](xs []T) [][]T {
	var out [][]T
	for i := range xs {
		for j := i + 1; j < len(xs); j++ {
			out = append(out, []T{xs[i], xs[j]})
		}
	}
	return out
}
func Grouped[T any](xs []T, n int) [][]T {
	var out [][]T
	for len(xs) > 0 {
		k := min(n, len(xs))
		out = append(out, xs[:k:k])
		xs = xs[k:]
	}
	return out
}
func GroupBy[T, K any](xs []T, f func(T) K) Map[K, []T] {
	m := NewMutMap[K, []T]()
	for _, x := range xs {
		k := f(x)
		old, _ := m.Lookup(k)
		m.Put(k, append(old, x))
	}
	return m.ToMap()
}

// MkString renders with Str. MkString(xs, "", sep, "") covers mkString(sep).
func MkString[T any](xs []T, start, sep, end string) string {
	ss := make([]string, len(xs))
	for i, x := range xs {
		ss[i] = Str(x)
	}
	return start + strings.Join(ss, sep) + end
}

// Buffer is a mutable ListBuffer/ArrayBuffer/Queue/Stack; index 0 is the head.
type Buffer[T any] struct{ xs []T }

func NewBuffer[T any](xs ...T) *Buffer[T] { return &Buffer[T]{slices.Clone(xs)} }
func (b *Buffer[T]) Append(xs ...T)       { b.xs = append(b.xs, xs...) }
func (b *Buffer[T]) Prepend(x T)          { b.xs = slices.Insert(b.xs, 0, x) }
func (b *Buffer[T]) Len() int             { return len(b.xs) }
func (b *Buffer[T]) IsEmpty() bool        { return len(b.xs) == 0 }
func (b *Buffer[T]) NonEmpty() bool       { return len(b.xs) != 0 }
func (b *Buffer[T]) At(i int) T           { return b.xs[i] }
func (b *Buffer[T]) SetAt(i int, x T)     { b.xs[i] = x }
func (b *Buffer[T]) Remove(i int) T       { x := b.xs[i]; b.xs = slices.Delete(b.xs, i, i+1); return x }
func (b *Buffer[T]) RemoveHead() T        { return b.popAt(0) }
func (b *Buffer[T]) RemoveLast() T        { return b.popAt(len(b.xs) - 1) }
func (b *Buffer[T]) Dequeue() T           { return b.popAt(0) }
func (b *Buffer[T]) Push(x T)             { b.Prepend(x) } // mutable.Stack
func (b *Buffer[T]) Pop() T               { return b.popAt(0) }
func (b *Buffer[T]) Head() T              { return Head(b.xs) }
func (b *Buffer[T]) Last() T              { return Last(b.xs) }
func (b *Buffer[T]) Clear()               { b.xs = nil }
func (b *Buffer[T]) ToSeq() []T           { return slices.Clone(b.xs) }
func (b *Buffer[T]) popAt(i int) T {
	if len(b.xs) == 0 {
		panic(NewNoSuchElementException("empty collection"))
	}
	return b.Remove(i)
}

// AsIterable is the pattern `case t: Iterable[_]`: Seq, Set and Map (as key/value
// StartsWith is String.startsWith.
func StartsWith(s, prefix string) bool { return strings.HasPrefix(s, prefix) }

// Indices is xs.indices: 0 until xs.length.
func Indices[T any](xs []T) []int {
	out := make([]int, len(xs))
	for i := range xs {
		out[i] = i
	}
	return out
}

// ToSeq is Set.toSeq.
func ToSeq[T any](s Set[T]) []T { return s.ToSeq() }

// SetFromSeq is Set(xs: _*).
func SetFromSeq[T any](xs []T) Set[T] { return SetOf(xs...) }

// MapFromSeq is Map(pairs: _*).
func MapFromSeq[K comparable, V any](pairs []Tuple2[K, V]) Map[K, V] {
	m := EmptyMap[K, V]()
	for _, p := range pairs {
		m = m.Updated(p.F1, p.F2)
	}
	return m
}

// NewPartialFunction builds a Scala PartialFunction from its isDefinedAt/apply pair;
// the port represents it as rt.PF (apply returns (Unit, isDefinedAt)).
func NewPartialFunction[T any](isDefinedAt func(T) bool, apply func(T)) PF[T, struct{}] {
	return func(x T) (struct{}, bool) {
		if isDefinedAt(x) {
			apply(x)
			return struct{}{}, true
		}
		return struct{}{}, false
	}
}

// tuples), but, as in Scala 2.13, not Option.
func AsIterable(a any) ([]any, bool) {
	switch x := a.(type) {
	case nil:
		return nil, false
	case AnySet:
		return x.AnyElems(), true
	case AnyMap:
		return Map1(x.AnyEntries(), func(e Tuple2[any, any]) any { return e }), true
	}
	return AsSeq(a)
}
