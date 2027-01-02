// Combinators of the fastparse deps package. See API.md.

package fastparse

import (
	"math"

	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// MaxRep is the unbounded repetition maximum.
const MaxRep = math.MaxInt

// RepOpts holds the repetition options (Scala rep(min, sep, max, exactly)).
type RepOpts struct {
	Min, Max, Exactly int
	NoWS              bool
}

// Pass always succeeds without consuming input (Scala Pass).
var Pass P[Unit] = func(c *Ctx) (Unit, bool) { return Unit{}, true }

// Fail always fails (Scala Fail).
func Fail[T any]() P[T] {
	return func(c *Ctx) (T, bool) {
		var zero T
		c.expect("fail")
		return zero, false
	}
}

// AnyChar consumes one character (Scala AnyChar).
var AnyChar P[Unit] = func(c *Ctx) (Unit, bool) {
	if c.Index >= len(c.Input) {
		c.expect("any character")
		return Unit{}, false
	}
	c.Index++
	return Unit{}, true
}

// End succeeds only at end of input (Scala End).
var End P[Unit] = func(c *Ctx) (Unit, bool) {
	if c.Index < len(c.Input) {
		c.expect("end-of-input")
		return Unit{}, false
	}
	return Unit{}, true
}

// Start succeeds only at index 0 (Scala Start).
var Start P[Unit] = func(c *Ctx) (Unit, bool) {
	return Unit{}, c.Index == 0
}

// Index is the current index as a parser result (Scala Index).
var Index P[int] = func(c *Ctx) (int, bool) { return c.Index, true }

// Lit matches a string literal (Scala "..." parser).
func Lit(s string) P[Unit] {
	want := []rune(s)
	return func(c *Ctx) (Unit, bool) {
		end := c.Index + len(want)
		if end <= len(c.Input) && string(c.Input[c.Index:end]) == s {
			c.Index = end
			return Unit{}, true
		}
		c.expect("\"" + s + "\"")
		return Unit{}, false
	}
}

// CharIn matches one character from the specs (Scala CharIn). Spec "a-z" is a range,
// "\\c" is a literal c, other characters are literal.
func CharIn(specs ...string) P[Unit] {
	pred := charPred(specs)
	return func(c *Ctx) (Unit, bool) {
		if c.Index < len(c.Input) && pred(c.Input[c.Index]) {
			c.Index++
			return Unit{}, true
		}
		c.expect("CharIn")
		return Unit{}, false
	}
}

// CharsWhile consumes at least min characters satisfying pred (Scala CharsWhile).
func CharsWhile(pred func(rune) bool, min int) P[Unit] {
	return func(c *Ctx) (Unit, bool) {
		start := c.Index
		for c.Index < len(c.Input) && pred(c.Input[c.Index]) {
			c.Index++
		}
		if c.Index-start < min {
			c.Index = start
			c.expect("CharsWhile")
			return Unit{}, false
		}
		return Unit{}, true
	}
}

// StringIn matches the longest of the given literals (Scala StringIn).
func StringIn(vals ...string) P[Unit] {
	return func(c *Ctx) (Unit, bool) {
		best := -1
		for _, v := range vals {
			n := len([]rune(v))
			end := c.Index + n
			if end <= len(c.Input) && string(c.Input[c.Index:end]) == v && n > best {
				best = n
			}
		}
		if best < 0 {
			c.expect("StringIn")
			return Unit{}, false
		}
		c.Index += best
		return Unit{}, true
	}
}

func charPred(specs []string) func(rune) bool {
	type rng struct{ lo, hi rune }
	var ranges []rng
	for _, sp := range specs {
		rs := []rune(sp)
		for i := 0; i < len(rs); i++ {
			if rs[i] == '\\' && i+1 < len(rs) {
				ranges = append(ranges, rng{rs[i+1], rs[i+1]})
				i++
			} else if i+2 < len(rs) && rs[i+1] == '-' {
				ranges = append(ranges, rng{rs[i], rs[i+2]})
				i += 2
			} else {
				ranges = append(ranges, rng{rs[i], rs[i]})
			}
		}
	}
	return func(r rune) bool {
		for _, g := range ranges {
			if r >= g.lo && r <= g.hi {
				return true
			}
		}
		return false
	}
}

// Seq2 is a ~ b (whitespace between the operands).
func Seq2[A, B any](a P[A], b P[B]) P[rt.Tuple2[A, B]] {
	return func(c *Ctx) (rt.Tuple2[A, B], bool) {
		var out rt.Tuple2[A, B]
		av, ok := a(c)
		if !ok {
			return out, false
		}
		postLhs := c.Index
		c.skipWS()
		preRhs := c.Index
		bv, ok := b(c)
		if !ok {
			return out, false
		}
		c.dropWS(postLhs, preRhs)
		out.F1, out.F2 = av, bv
		return out, true
	}
}

// dropWS gives back the whitespace before a right operand that consumed
// nothing, unless the input is exhausted, as fastparse's ~ does.
func (c *Ctx) dropWS(postLhs, preRhs int) {
	if c.Index <= preRhs && c.Index < len(c.Input) {
		c.Index = postLhs
	}
}

// Seq2WS is a ~ b with ws as the implicit whitespace instead of the context's.
func Seq2WS[A, B any](a P[A], b P[B], ws P[Unit]) P[rt.Tuple2[A, B]] {
	return func(c *Ctx) (rt.Tuple2[A, B], bool) {
		var out rt.Tuple2[A, B]
		av, ok := a(c)
		if !ok {
			return out, false
		}
		postLhs := c.Index
		ws(c)
		preRhs := c.Index
		bv, ok := b(c)
		if !ok {
			return out, false
		}
		c.dropWS(postLhs, preRhs)
		out.F1, out.F2 = av, bv
		return out, true
	}
}

// Seq2NW is a ~~ b (no whitespace between the operands).
func Seq2NW[A, B any](a P[A], b P[B]) P[rt.Tuple2[A, B]] {
	return func(c *Ctx) (rt.Tuple2[A, B], bool) {
		var out rt.Tuple2[A, B]
		av, ok := a(c)
		if !ok {
			return out, false
		}
		bv, ok := b(c)
		if !ok {
			return out, false
		}
		out.F1, out.F2 = av, bv
		return out, true
	}
}

// Cut is p./ : after p succeeds, failure of the rest of the sequence is not backtracked.
func Cut[T any](p P[T]) P[T] {
	return func(c *Ctx) (T, bool) {
		v, ok := p(c)
		if ok {
			c.Cut = true
		}
		return v, ok
	}
}

// Alt is p1 | p2 | ... (the first alternative that succeeds).
func Alt[T any](ps ...P[T]) P[T] {
	return func(c *Ctx) (T, bool) {
		start := c.Index
		for _, p := range ps {
			v, ok, cut := attempt(c, p)
			if ok {
				return v, true
			}
			if cut {
				var zero T
				return zero, false
			}
			c.Index = start
		}
		c.freshFailure()
		var zero T
		return zero, false
	}
}

// Opt is p.? .
func Opt[T any](p P[T]) P[rt.Option[T]] {
	return func(c *Ctx) (rt.Option[T], bool) {
		start := c.Index
		v, ok, cut := attempt(c, p)
		if ok {
			return rt.Some(v), true
		}
		if cut {
			return rt.None[T](), false
		}
		c.Index = start
		return rt.None[T](), true
	}
}

// Not is !p (no consumption).
func Not[T any](p P[T]) P[Unit] {
	return func(c *Ctx) (Unit, bool) {
		start, startCut := c.Index, c.Cut
		c.quiet++
		_, ok := p(c)
		c.quiet--
		c.Index, c.Cut = start, startCut
		if ok {
			c.freshFailure()
		}
		return Unit{}, !ok
	}
}

// Lookahead is &(p) (no consumption).
func Lookahead[T any](p P[T]) P[Unit] {
	return func(c *Ctx) (Unit, bool) {
		start, startCut := c.Index, c.Cut
		c.quiet++
		_, ok := p(c)
		c.quiet--
		c.Cut = startCut
		if ok {
			c.Index = start
		}
		return Unit{}, ok
	}
}

// Rep is p.rep (whitespace-aware, min 0, unbounded).
func Rep[T any](p P[T]) P[[]T] {
	return RepOf(p, RepOpts{Min: 0, Max: MaxRep, Exactly: -1})
}

// SourceRepList: FastParse 2.2.2 (Li Haoyi, MIT; pinned published
// Maven source and POM) GenericRepeatedImplicit0 initializes
// mutable.Buffer, accumulates successful values and returns acc.toSeq
// (Scala 2.13.18 immutable.Seq factory List). The selected existing
// native repetition/cut engine remains held; original result built once.
func SourceRepList[T any](p P[T])P[sourcewriterlist.List[T]]{
    return SourceRepListOf(p,RepOpts{Min:0,Max:MaxRep,Exactly:-1})
}
func SourceRepListOf[T any](p P[T],opts RepOpts)P[sourcewriterlist.List[T]]{
    rep:=RepOf(p,opts)
    return func(c *Ctx)(sourcewriterlist.List[T],bool){
        values,ok:=rep(c);if !ok{return sourcewriterlist.List[T]{},false}
        return sourcewriterlist.Literal(values...),true
    }
}

// RepX is p.repX (no whitespace, min 0, unbounded).
func RepX[T any](p P[T]) P[[]T] {
	return RepOf(p, RepOpts{Min: 0, Max: MaxRep, Exactly: -1, NoWS: true})
}

// RepOf is p.rep(min, max, exactly) or p.repX with NoWS.
func RepOf[T any](p P[T], o RepOpts) P[[]T] {
	return RepSepOf[T, struct{}](p, nil, o)
}

// RepSepOf is p.rep(sep = s, min, max, exactly). sep may be nil.
func RepSepOf[T, U any](p P[T], sep P[U], o RepOpts) P[[]T] {
	return func(c *Ctx) ([]T, bool) {
		var out []T
		count := 0
		for count < o.Max {
			if o.Exactly >= 0 && count == o.Exactly {
				break
			}
			before, sepCut := c.Index, false
			if count > 0 {
				if !o.NoWS {
					c.skipWS()
				}
				if sep != nil {
					_, ok, cut := attempt(c, sep)
					if !ok {
						if cut {
							return out, false
						}
						c.Index = before
						break
					}
					sepCut = cut
					if !o.NoWS {
						c.skipWS()
					}
				}
			}
			v, ok, cut := attempt(c, p)
			if !ok {
				if cut || sepCut {
					return out, false
				}
				c.Index = before
				break
			}
			out = append(out, v)
			count++
			if c.Index == before {
				break
			}
		}
		if count < o.Min || (o.Exactly >= 0 && count != o.Exactly) {
			c.freshFailure()
			return out, false
		}
		return out, true
	}
}

// Map is p.map(f).
func Map[A, B any](p P[A], f func(A) B) P[B] {
	return func(c *Ctx) (B, bool) {
		v, ok := p(c)
		if !ok {
			var zero B
			return zero, false
		}
		return f(v), true
	}
}

// FlatMap is p.flatMapX(f): no whitespace is consumed before the parser returned by f.
func FlatMap[A, B any](p P[A], f func(A) P[B]) P[B] {
	return func(c *Ctx) (B, bool) {
		v, ok := p(c)
		if !ok {
			var zero B
			return zero, false
		}
		return f(v)(c)
	}
}

// FlatMapWS is p.flatMap(f): whitespace is consumed before the parser returned by f.
func FlatMapWS[A, B any](p P[A], f func(A) P[B]) P[B] {
	return FlatMap(p, func(v A) P[B] {
		q := f(v)
		return func(c *Ctx) (B, bool) {
			c.skipWS()
			return q(c)
		}
	})
}

// Filter is p.filter(f); a rejected value fails where p stopped.
func Filter[A any](p P[A], f func(A) bool) P[A] {
	return func(c *Ctx) (A, bool) {
		v, ok := p(c)
		if ok && f(v) {
			return v, true
		}
		if ok {
			c.freshFailure()
		}
		var zero A
		return zero, false
	}
}

// Capture is p.! : the matched text of p.
func Capture[T any](p P[T]) P[string] {
	return func(c *Ctx) (string, bool) {
		start := c.Index
		if _, ok := p(c); !ok {
			return "", false
		}
		return string(c.Input[start:c.Index]), true
	}
}

// Opaque is p.opaque(label): a single expected label replaces p's inner labels.
func Opaque[T any](p P[T], label string) P[T] {
	return func(c *Ctx) (T, bool) {
		start := c.Index
		c.quiet++
		v, ok := p(c)
		c.quiet--
		if !ok {
			c.Index = start
			c.expect(label)
		}
		return v, ok
	}
}

// NoTrace runs p without recording expected labels.
func NoTrace[T any](p P[T]) P[T] {
	return func(c *Ctx) (T, bool) {
		c.noTrace++
		v, ok := p(c)
		c.noTrace--
		return v, ok
	}
}

// NoCut is NoCut(p): cuts inside p do not affect the surrounding choice points.
func NoCut[T any](p P[T]) P[T] {
	return func(c *Ctx) (T, bool) {
		cut := c.Cut
		v, ok := p(c)
		c.Cut = cut
		return v, ok
	}
}

// Def is a named parser (Scala def name[$: P] = P(body)). The body is built lazily on
// each run so that recursive grammars do not recurse during construction.
func Def[T any](name string, body func() P[T]) P[T] {
	return func(c *Ctx) (T, bool) {
		start, mark := c.Index, len(c.labels)
		v, ok := body()(c)
		if c.traceIndex >= 0 {
			if start >= c.traceIndex && len(c.labels) > mark {
				c.labels = append(c.labels[:mark], name)
			}
			if !ok {
				c.failureStack = append([]Frame{{Name: name, Index: start}}, c.failureStack...)
			}
		}
		return v, ok
	}
}
