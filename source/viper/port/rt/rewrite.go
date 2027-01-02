package rt

import "reflect"

// structureMapper is implemented by the containers that the tree rewriter
// matches before nodes: Map, tuples, Option and Either.
type structureMapper interface{ mapStructure(f func(any) any) any }

// MapStructure rebuilds a Map, tuple, Option or Either with f applied to its
// parts. The static type is kept, as Scala's erased containers would; a part
// that no longer fits it widens the container's element type to any.
func MapStructure(a any, f func(any) any) (any, bool) {
	if m, ok := a.(structureMapper); ok {
		return m.mapStructure(f), true
	}
	return nil, false
}

// IsStructure reports whether MapStructure applies to a.
func IsStructure(a any) bool { _, ok := a.(structureMapper); return ok }

type iterableMapper interface{ mapIterable(f func(any) any) any }

// MapIterable is MapStructure for the remaining Iterables: Seq and Set.
func MapIterable(a any, f func(any) any) (any, bool) {
	if s, ok := a.(iterableMapper); ok {
		return s.mapIterable(f), true
	}
	xs, ok := AsSeq(a)
	if !ok {
		return nil, false
	}
	t := reflect.TypeOf(a)
	typed, wide := reflect.MakeSlice(t, len(xs), len(xs)), make([]any, len(xs))
	fits := true
	for i, x := range xs {
		y := f(x)
		wide[i] = y
		if !fits || y == nil {
			continue
		}
		if v := reflect.ValueOf(y); v.Type().AssignableTo(t.Elem()) {
			typed.Index(i).Set(v)
		} else {
			fits = false
		}
	}
	if !fits {
		return wide, true
	}
	return typed.Interface(), true
}

// fit converts a to T; null fits every reference type.
func fit[T any](a any) (T, bool) {
	if a == nil {
		var z T
		return z, true
	}
	t, ok := a.(T)
	return t, ok
}

func (m Map[K, V]) mapStructure(f func(any) any) any {
	var typed Map[K, V]
	var wide Map[any, any]
	fits := true
	for _, e := range m.Entries() {
		k, v := f(e.F1), f(e.F2)
		wide = wide.Updated(k, v)
		kk, ok1 := fit[K](k)
		vv, ok2 := fit[V](v)
		if fits = fits && ok1 && ok2; fits {
			typed = typed.Updated(kk, vv)
		}
	}
	if !fits {
		return wide
	}
	return typed
}

func (s Set[T]) mapIterable(f func(any) any) any {
	ys := Map1(s.ToSeq(), func(x T) any { return f(x) })
	var typed Set[T]
	for _, y := range ys {
		t, ok := fit[T](y)
		if !ok {
			return SetOf(ys...)
		}
		typed = typed.Plus(t)
	}
	return typed
}

func (o Option[T]) mapStructure(f func(any) any) any {
	if !o.ok {
		return o
	}
	y := f(o.v)
	if t, ok := fit[T](y); ok {
		return Some(t)
	}
	return Some(y)
}

func (e Either[L, R]) mapStructure(f func(any) any) any {
	if e.right {
		y := f(e.r)
		if r, ok := fit[R](y); ok {
			return Right[L](r)
		}
		return Right[any](y)
	}
	y := f(e.l)
	if l, ok := fit[L](y); ok {
		return Left[L, R](l)
	}
	return Left[any, any](y)
}

func (t Tuple2[A, B]) mapStructure(f func(any) any) any {
	x, y := f(t.F1), f(t.F2)
	a, ok1 := fit[A](x)
	b, ok2 := fit[B](y)
	if ok1 && ok2 {
		return T2(a, b)
	}
	return T2(x, y)
}

func (t Tuple3[A, B, C]) mapStructure(f func(any) any) any {
	x, y, z := f(t.F1), f(t.F2), f(t.F3)
	a, ok1 := fit[A](x)
	b, ok2 := fit[B](y)
	c, ok3 := fit[C](z)
	if ok1 && ok2 && ok3 {
		return T3(a, b, c)
	}
	return T3(x, y, z)
}

func (t Tuple4[A, B, C, D]) mapStructure(f func(any) any) any {
	x, y, z, w := f(t.F1), f(t.F2), f(t.F3), f(t.F4)
	a, ok1 := fit[A](x)
	b, ok2 := fit[B](y)
	c, ok3 := fit[C](z)
	d, ok4 := fit[D](w)
	if ok1 && ok2 && ok3 && ok4 {
		return T4(a, b, c, d)
	}
	return T4(x, y, z, w)
}

func (t Tuple5[A, B, C, D, E]) mapStructure(f func(any) any) any {
	x, y, z, w, v := f(t.F1), f(t.F2), f(t.F3), f(t.F4), f(t.F5)
	a, ok1 := fit[A](x)
	b, ok2 := fit[B](y)
	c, ok3 := fit[C](z)
	d, ok4 := fit[D](w)
	e, ok5 := fit[E](v)
	if ok1 && ok2 && ok3 && ok4 && ok5 {
		return T5(a, b, c, d, e)
	}
	return T5(x, y, z, w, v)
}
