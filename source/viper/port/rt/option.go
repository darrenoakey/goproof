package rt

type Option[T any] struct {
	v  T
	ok bool
}

// AnyOption is implemented by every Option instantiation.
type AnyOption interface {
	AnyGet() (any, bool)
	IsDefined() bool
}

func Some[T any](v T) Option[T] { return Option[T]{v, true} }
func None[T any]() Option[T]    { return Option[T]{} }

// OptionOf is Option(x) for nilable values.
func OptionOf[T any](v T) Option[T] {
	if any(v) == nil {
		return None[T]()
	}
	return Some(v)
}

func (o Option[T]) AnyGet() (any, bool) {
	if !o.ok {
		return nil, false
	}
	return o.v, true
}
// GetOrNil returns the value, or the zero value if empty (Scala orNull on a reference type).
func (o Option[T]) GetOrNil() T { return o.v }

func (o Option[T]) Get() T {
	if !o.ok {
		panic(NewNoSuchElementException("None.get"))
	}
	return o.v
}

// Unpack returns the value and whether it is defined, for pattern matches.
func (o Option[T]) Unpack() (T, bool) { return o.v, o.ok }
func (o Option[T]) IsDefined() bool   { return o.ok }
func (o Option[T]) NonEmpty() bool    { return o.ok }
func (o Option[T]) IsEmpty() bool     { return !o.ok }
func (o Option[T]) GetOrElse(f func() T) T {
	if o.ok {
		return o.v
	}
	return f()
}
func (o Option[T]) OrElse(f func() Option[T]) Option[T] {
	if o.ok {
		return o
	}
	return f()
}
func (o Option[T]) Map[B any](f func(T) B) Option[B] {
	if o.ok {
		return Some(f(o.v))
	}
	return None[B]()
}
func (o Option[T]) FlatMap[B any](f func(T) Option[B]) Option[B] {
	if o.ok {
		return f(o.v)
	}
	return None[B]()
}
func (o Option[T]) Fold[B any](empty func() B, f func(T) B) B {
	if o.ok {
		return f(o.v)
	}
	return empty()
}
func (o Option[T]) Filter(p func(T) bool) Option[T] {
	if o.ok && p(o.v) {
		return o
	}
	return None[T]()
}
func (o Option[T]) Foreach(f func(T)) {
	if o.ok {
		f(o.v)
	}
}
func (o Option[T]) Exists(p func(T) bool) bool { return o.ok && p(o.v) }
func (o Option[T]) Forall(p func(T) bool) bool { return !o.ok || p(o.v) }
func (o Option[T]) Contains(x T) bool          { return o.ok && Equal(o.v, x) }
func (o Option[T]) ToSeq() []T {
	if o.ok {
		return []T{o.v}
	}
	return nil
}
func (o Option[T]) Equals(other any) bool {
	p, ok := other.(AnyOption)
	if !ok {
		return false
	}
	v, def := p.AnyGet()
	return def == o.ok && (!def || Equal(o.v, v))
}
func (o Option[T]) HashCode() int32 {
	if !o.ok {
		return 0
	}
	return 17*31 + Hash(o.v)
}
func (o Option[T]) String() string {
	if !o.ok {
		return "None"
	}
	return "Some(" + Str(o.v) + ")"
}

// UpOption is covariance for Option.
func UpOption[B, A any](o Option[A]) Option[B] {
	if !o.ok {
		return None[B]()
	}
	return Some(As[B](o.v))
}

type Either[L, R any] struct {
	l     L
	r     R
	right bool
}

func Left[L, R any](l L) Either[L, R]  { return Either[L, R]{l: l} }
func Right[L, R any](r R) Either[L, R] { return Either[L, R]{r: r, right: true} }

// ProductPrefix and ProductElements: Left and Right are case classes.
func (e Either[L, R]) ProductPrefix() string {
	if e.right {
		return "Right"
	}
	return "Left"
}
func (e Either[L, R]) ProductElements() []any {
	if e.right {
		return []any{e.r}
	}
	return []any{e.l}
}

func (e Either[L, R]) IsLeft() bool  { return !e.right }
func (e Either[L, R]) IsRight() bool { return e.right }
func (e Either[L, R]) LeftGet() L {
	if e.right {
		panic(NewNoSuchElementException("Either.left.get on Right"))
	}
	return e.l
}
func (e Either[L, R]) RightGet() R {
	if !e.right {
		panic(NewNoSuchElementException("Either.right.get on Left"))
	}
	return e.r
}
func (e Either[L, R]) Fold[B any](f func(L) B, g func(R) B) B {
	if e.right {
		return g(e.r)
	}
	return f(e.l)
}
func (e Either[L, R]) Map[B any](f func(R) B) Either[L, B] {
	if e.right {
		return Right[L](f(e.r))
	}
	return Left[L, B](e.l)
}
func (e Either[L, R]) FlatMap[B any](f func(R) Either[L, B]) Either[L, B] {
	if e.right {
		return f(e.r)
	}
	return Left[L, B](e.l)
}
func (e Either[L, R]) Equals(other any) bool {
	o, ok := other.(Either[L, R])
	if !ok || o.right != e.right {
		return false
	}
	if e.right {
		return Equal(e.r, o.r)
	}
	return Equal(e.l, o.l)
}

// HashCode hashes the case class and its active payload, not the unused Go field.
func (e Either[L, R]) HashCode() int32 { return ProductHash(e) }
func (e Either[L, R]) String() string {
	if e.right {
		return "Right(" + Str(e.r) + ")"
	}
	return "Left(" + Str(e.l) + ")"
}
