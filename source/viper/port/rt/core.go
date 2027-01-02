// Package rt holds the Scala/Java standard-library behaviour the translated
// Viper sources rely on. It is support code, counted separately from
// translated upstream files.
package rt

import (
	"fmt"
	"hash/fnv"
	"math/big"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"
)

// SelfHolder gives embedded base structs access to the outermost object, so
// that translated base-class code keeps Scala's virtual dispatch.
type SelfHolder struct{ self any }

func (h *SelfHolder) InitSelf(self any) { h.self = self }
func (h *SelfHolder) Self() any         { return h.self }

// Lazy is a Scala lazy val: initialised at most once, retried after a panic.
type Lazy[T any] struct {
	mu   sync.Mutex
	done bool
	v    T
}

func (l *Lazy[T]) Get(init func() T) T {
	l.mu.Lock()
	defer l.mu.Unlock()
	if !l.done {
		l.v = init()
		l.done = true
	}
	return l.v
}

// GetQualified uses the same lazy cell and lock as Get. This private
// source-boundary operation can refuse an unavailable initializer
// without publishing a value or qualifying an already initialized
// ordinary value. It does not change Get's existing behavior.
func (l *Lazy[T]) GetQualified(init func()(T,bool),admitCached func(T)bool)(T,bool){
    l.mu.Lock()
    defer l.mu.Unlock()
    var zero T
    if l.done{
        if !admitCached(l.v){return zero,false}
        return l.v,true
    }
    v,known:=init()
    if !known{return zero,false}
    l.v=v
    l.done=true
    return v,true
}

// Product is implemented by every translated case class and case object.
type Product interface {
	ProductPrefix() string
	ProductElements() []any
}
type equaler interface{ Equals(other any) bool }
type hasher interface{ HashCode() int32 }

// Same is Scala's reference equality (eq).
func Same(a, b any) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	ta := reflect.TypeOf(a)
	if ta != reflect.TypeOf(b) {
		return false
	}
	if ta.Kind() == reflect.Slice {
		va, vb := reflect.ValueOf(a), reflect.ValueOf(b)
		return va.Len() == vb.Len() && va.Pointer() == vb.Pointer()
	}
	return ta.Comparable() && a == b
}

// Equal is Scala's ==.
func Equal(a, b any) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	if e, ok := a.(equaler); ok {
		return e.Equals(b)
	}
	if x, ok := a.(*big.Int); ok {
		y, ok := b.(*big.Int)
		return ok && x.Cmp(y) == 0
	}
	ta := reflect.TypeOf(a)
	if p, ok := a.(Product); ok {
		if ta != reflect.TypeOf(b) {
			return false
		}
		if ta.Kind() == reflect.Pointer && reflect.ValueOf(a).Pointer() == reflect.ValueOf(b).Pointer() {
			return true
		}
		return equalSeq(p.ProductElements(), b.(Product).ProductElements())
	}
	if ta.Kind() == reflect.Slice {
		if reflect.TypeOf(b).Kind() != reflect.Slice {
			return false
		}
		x, _ := AsSeq(a)
		y, _ := AsSeq(b)
		return equalSeq(x, y)
	}
	return ta == reflect.TypeOf(b) && ta.Comparable() && a == b
}

func equalSeq(a, b []any) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !Equal(a[i], b[i]) {
			return false
		}
	}
	return true
}

func hashString(s string) int32 {
	h := fnv.New32a()
	_, _ = h.Write([]byte(s))
	return int32(h.Sum32())
}

// Hash is consistent with Equal.
func Hash(a any) int32 {
	switch x := a.(type) {
	case nil:
		return 0
	case hasher:
		return x.HashCode()
	case string:
		return hashString(x)
	case int:
		return int32(x) ^ int32(uint64(x)>>32)
	case bool:
		if x {
			return 1231
		}
		return 1237
	case *big.Int:
		return hashString(x.String())
	case Product:
		return ProductHash(x)
	}
	v := reflect.ValueOf(a)
	switch v.Kind() {
	case reflect.Slice:
		h := int32(7)
		xs, _ := AsSeq(a)
		for _, e := range xs {
			h = h*31 + Hash(e)
		}
		return h
	case reflect.Pointer, reflect.Func, reflect.Chan, reflect.UnsafePointer:
		p := v.Pointer()
		return int32(p) ^ int32(uint64(p)>>32)
	}
	return hashString(fmt.Sprintf("%T:%v", a, a))
}

// ProductHash is ScalaRunTime._hashCode: the structural hash of a case class.
func ProductHash(x Product) int32 {
	h := hashString(x.ProductPrefix())
	for _, e := range x.ProductElements() {
		h = h*31 + Hash(e)
	}
	return h
}

// AsSeq views any slice as []any.
func AsSeq(a any) ([]any, bool) {
	if xs, ok := a.([]any); ok {
		return xs, true
	}
	v := reflect.ValueOf(a)
	if v.Kind() != reflect.Slice {
		return nil, false
	}
	out := make([]any, v.Len())
	for i := range out {
		out[i] = v.Index(i).Interface()
	}
	return out, true
}

// As is asInstanceOf, with null mapped to the zero value.
func As[T any](a any) T {
	if a == nil {
		var z T
		return z
	}
	t, ok := a.(T)
	if !ok {
		panic(NewClassCastException(fmt.Sprintf("%T cannot be cast to %T", a, *new(T))))
	}
	return t
}

func CastSeq[T any](a any) []T {
	if xs, ok := a.([]T); ok {
		return xs
	}
	xs, ok := AsSeq(a)
	if !ok {
		panic(NewClassCastException(fmt.Sprintf("%T is not a Seq", a)))
	}
	out := make([]T, len(xs))
	for i, x := range xs {
		out[i] = As[T](x)
	}
	return out
}

func CastOption[T any](a any) Option[T] {
	if o, ok := a.(Option[T]); ok {
		return o
	}
	o, ok := a.(AnyOption)
	if !ok {
		panic(NewClassCastException(fmt.Sprintf("%T is not an Option", a)))
	}
	v, def := o.AnyGet()
	if !def {
		return None[T]()
	}
	return Some(As[T](v))
}

// Str is Scala's String.valueOf / interpolation rendering.
func Str(a any) string {
	switch x := a.(type) {
	case nil:
		return "null"
	case string:
		return x
	case fmt.Stringer:
		return x.String()
	case error:
		return x.Error()
	case bool:
		return strconv.FormatBool(x)
	case rune:
		return string(x)
	case float64:
		return DoubleToString(x)
	case Product:
		es := x.ProductElements()
		if len(es) == 0 {
			return x.ProductPrefix()
		}
		return x.ProductPrefix() + "(" + joinAny(es, ",") + ")"
	}
	if xs, ok := AsSeq(a); ok {
		return "List(" + joinAny(xs, ", ") + ")"
	}
	return fmt.Sprint(a)
}

func joinAny(xs []any, sep string) string {
	ss := make([]string, len(xs))
	for i, x := range xs {
		ss[i] = Str(x)
	}
	return strings.Join(ss, sep)
}

// PF is a Scala PartialFunction; the bool reports isDefinedAt.
type PF[A, B any] = func(A) (B, bool)

func OrElse[A, B any](f, g PF[A, B]) PF[A, B] {
	return func(a A) (B, bool) {
		if b, ok := f(a); ok {
			return b, true
		}
		return g(a)
	}
}
func EmptyPF[A, B any]() PF[A, B] {
	return func(A) (B, bool) { var z B; return z, false }
}
func TotalPF[A, B any](f func(A) B) PF[A, B] { return func(a A) (B, bool) { return f(a), true } }

type Tuple2[A, B any] struct {
	F1 A
	F2 B
}
type Tuple3[A, B, C any] struct {
	F1 A
	F2 B
	F3 C
}
type Tuple4[A, B, C, D any] struct {
	F1 A
	F2 B
	F3 C
	F4 D
}
type Tuple5[A, B, C, D, E any] struct {
	F1 A
	F2 B
	F3 C
	F4 D
	F5 E
}

func T2[A, B any](a A, b B) Tuple2[A, B]                       { return Tuple2[A, B]{a, b} }
func T3[A, B, C any](a A, b B, c C) Tuple3[A, B, C]            { return Tuple3[A, B, C]{a, b, c} }
func T4[A, B, C, D any](a A, b B, c C, d D) Tuple4[A, B, C, D] { return Tuple4[A, B, C, D]{a, b, c, d} }
func T5[A, B, C, D, E any](a A, b B, c C, d D, e E) Tuple5[A, B, C, D, E] {
	return Tuple5[A, B, C, D, E]{a, b, c, d, e}
}

func (t Tuple2[A, B]) ProductPrefix() string           { return "" }
func (t Tuple2[A, B]) ProductElements() []any          { return []any{t.F1, t.F2} }
func (t Tuple3[A, B, C]) ProductPrefix() string        { return "" }
func (t Tuple3[A, B, C]) ProductElements() []any       { return []any{t.F1, t.F2, t.F3} }
func (t Tuple4[A, B, C, D]) ProductPrefix() string     { return "" }
func (t Tuple4[A, B, C, D]) ProductElements() []any    { return []any{t.F1, t.F2, t.F3, t.F4} }
func (t Tuple5[A, B, C, D, E]) ProductPrefix() string  { return "" }
func (t Tuple5[A, B, C, D, E]) ProductElements() []any { return []any{t.F1, t.F2, t.F3, t.F4, t.F5} }

// SortedStrings returns a sorted copy.
func SortedStrings(xs []string) []string {
	out := append([]string(nil), xs...)
	sort.Strings(out)
	return out
}
