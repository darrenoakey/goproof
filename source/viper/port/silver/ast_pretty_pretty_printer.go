// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/pretty/PrettyPrinter.scala

package silver

import (
	"fmt"
	"strings"
    "unicode/utf8"

	"gobra-direct/viper/rt"
)

// Bounce is the trampoline implementation based on
// http://blog.richdougherty.com/2009/04/tail-calls-tailrec-and-trampolines.html, with some
// extensions from "Stackless Scala with Free Monads" by Runar Oli Bjarnason.
type Bounce interface {
	Is_Bounce()
	RunT() any
	Resume() rt.Either[func() Bounce, any]
}

// Call is case class Call[+A](k: () => Bounce[A]).
type Call struct {
	BounceBase
	k func() Bounce
}

func NewCall(k func() Bounce) *Call {
	x := &Call{k: k}
	x.InitSelf(x)
	return x
}

func (x *Call) K() func() Bounce       { return x.k }
func (*Call) ProductPrefix() string    { return "Call" }
func (x *Call) ProductElements() []any { return []any{x.k} }

// Done is case class Done[+A](result: A).
type Done struct {
	BounceBase
	result any
}

func NewDone(result any) *Done {
	x := &Done{result: result}
	x.InitSelf(x)
	return x
}

func (x *Done) Result() any            { return x.result }
func (*Done) ProductPrefix() string    { return "Done" }
func (x *Done) ProductElements() []any { return []any{x.result} }

// FlatMap is case class FlatMap[A,+B](ta: Bounce[A], k: A => Bounce[B]).
type FlatMap struct {
	BounceBase
	ta Bounce
	k  func(any) Bounce
}

func NewFlatMap(ta Bounce, k func(any) Bounce) *FlatMap {
	x := &FlatMap{ta: ta, k: k}
	x.InitSelf(x)
	return x
}

func (x *FlatMap) Ta() Bounce             { return x.ta }
func (x *FlatMap) K() func(any) Bounce    { return x.k }
func (*FlatMap) ProductPrefix() string    { return "FlatMap" }
func (x *FlatMap) ProductElements() []any { return []any{x.ta, x.k} }

// BounceBase provides the shared trampoline operations of Bounce.
type BounceBase struct{ rt.SelfHolder }

func (*BounceBase) Is_Bounce() {}

// RunT runs the trampoline until a value is produced.
func (b *BounceBase) RunT() any {
	return Bounce_RunT(b.Self().(Bounce))
}

// Resume advances the trampoline by one step: either a continuation or a value.
func (b *BounceBase) Resume() rt.Either[func() Bounce, any] {
	return Bounce_Resume(b.Self().(Bounce))
}

// Bounce_RunT is the tail-recursive Bounce.runT.
func Bounce_RunT(self Bounce) any {
	for {
		r := Bounce_Resume(self)
		if r.IsRight() {
			return r.RightGet()
		}
		self = r.LeftGet()()
	}
}

// Bounce_Resume is the tail-recursive Bounce.resume.
func Bounce_Resume(self Bounce) rt.Either[func() Bounce, any] {
	for {
		switch x := self.(type) {
		case *Done:
			return rt.Right[func() Bounce, any](x.result)
		case *Call:
			return rt.Left[func() Bounce, any](x.k)
		case *FlatMap:
			f := x.k
			switch a := x.ta.(type) {
			case *Done:
				self = f(a.result)
			case *Call:
				k := a.k
				return rt.Left[func() Bounce, any](func() Bounce { return Bounce_FlatMap(k(), f) })
			case *FlatMap:
				g := a.k
				self = Bounce_FlatMap(a.ta, func(v any) Bounce { return Bounce_FlatMap(g(v), f) })
			default:
				panic(rt.NewMatchError(a))
			}
		default:
			panic(rt.NewMatchError(self))
		}
	}
}

// Bounce_FlatMap is Bounce.flatMap[B](f: A => Bounce[B]).
func Bounce_FlatMap(self Bounce, f func(any) Bounce) Bounce {
	if x, ok := self.(*FlatMap); ok {
		g := x.k
		return NewFlatMap(x.ta, func(v any) Bounce { return Bounce_FlatMap(g(v), f) })
	}
	return NewFlatMap(self, f)
}

// Bounce_Map is Bounce.map[B](f: A => B).
func Bounce_Map(self Bounce, f func(any) any) Bounce {
	return Bounce_FlatMap(self, func(a any) Bounce { return NewDone(f(a)) })
}

// ---- PrettyPrintPrimitives

// Bounce is not generic in Go. The result types are: Cont yields a TreeCont, TreeCont and OutGroup yield an Out,
// and Out yields a *layoutSeq. All of them are type aliases, so that the type assertions on results are exact.

// Cont is the type alias PrettyPrintPrimitives#Cont: IW => TreeCont => Bounce[TreeCont].
// The document `nil` is the Go nil value, see PrettyPrintPrimitives_Nil.
type Cont = func(IW) func(TreeCont) Bounce

// IW is (Indent, Width).
type IW struct {
	I int
	W int
}

// Layout is the pretty-printed text.
type Layout = string

// Horizontal is a boolean flag whether the current group fits on one line.
type Horizontal = bool

// Remaining is the remaining width.
type Remaining = int

// Out is Remaining => Bounce[Seq[Layout]].
type Out = func(Remaining) Bounce

// OutGroup is Horizontal => Out => Bounce[Out].
type OutGroup = func(Horizontal) func(Out) Bounce

// Dq is Queue[(Position, OutGroup)]. Its slices are never modified in place.
type Dq = []rt.Tuple2[int, OutGroup]

// TreeCont is Position => Dq => Bounce[Out].
type TreeCont = func(int) func(Dq) Bounce

// layoutSeq is the immutable List behind Seq[Layout], which is only ever prepended to. The empty Seq is nil.
type layoutSeq struct {
	head Layout
	tail *layoutSeq
}

// layoutLength is String.length, which counts UTF-16 code units.
func layoutLength(s Layout) int {
	n := 0
	for _, r := range s {
		if r > 0xFFFF {
			n++
		}
		n++
	}
	return n
}

// PrettyPrintPrimitives is the trait PrettyPrintPrimitives: the primitive document combinators.
// Its Scala type aliases are expanded: Indent = int, Width = int, Layout = string, Position = int,
// Remaining = int, Horizontal = bool, Horizontals/P/C = []bool, Spec = func(int, int) func(bool) func(int) func(int) (int, int, string),
// State/Lazy/Out/OutGroup/Dq/TreeCont/IW/Cont as declared above and below.
type PrettyPrintPrimitives interface {
	Is_PrettyPrintPrimitives()
	Text(t string) Cont
	Line(repl Layout) Cont
	Group(d Cont) Cont
	Nest(j int, d Cont) Cont
	Pretty(w int, d Cont) Layout
	Nil() Cont
	Scan(l int, out OutGroup, c TreeCont) Bounce
	Leave(c TreeCont) TreeCont
	Prune(c TreeCont) TreeCont
}

type PrettyPrintPrimitivesBase struct{ rt.SelfHolder }

func (*PrettyPrintPrimitivesBase) Is_PrettyPrintPrimitives() {}

func (*PrettyPrintPrimitivesBase) Text(t string) Cont { return PrettyPrintPrimitives_Text(t) }

func (*PrettyPrintPrimitivesBase) Line(repl Layout) Cont { return PrettyPrintPrimitives_Line(repl) }

func (*PrettyPrintPrimitivesBase) Group(d Cont) Cont { return PrettyPrintPrimitives_Group(d) }

func (*PrettyPrintPrimitivesBase) Nest(j int, d Cont) Cont { return PrettyPrintPrimitives_Nest(j, d) }

func (*PrettyPrintPrimitivesBase) Pretty(w int, d Cont) Layout {
	return PrettyPrintPrimitives_Pretty(w, d)
}

func (*PrettyPrintPrimitivesBase) Nil() Cont { return PrettyPrintPrimitives_Nil }

func (*PrettyPrintPrimitivesBase) Scan(l int, out OutGroup, c TreeCont) Bounce {
	return PrettyPrintPrimitives_Scan(l, out, c)
}

func (*PrettyPrintPrimitivesBase) Leave(c TreeCont) TreeCont { return PrettyPrintPrimitives_Leave(c) }

func (*PrettyPrintPrimitivesBase) Prune(c TreeCont) TreeCont { return PrettyPrintPrimitives_Prune(c) }

// PrettyPrintPrimitives_Scan is `def scan(l: Width, out: OutGroup)(c: TreeCont): Bounce[TreeCont]`.
func PrettyPrintPrimitives_Scan(l int, out OutGroup, c TreeCont) Bounce {
	return PrettyPrintPrimitives_Step(func() TreeCont {
		return func(p int) func(Dq) Bounce {
			return func(dq Dq) Bounce {
				if len(dq) == 0 {
					return NewCall(func() Bounce {
						return Bounce_FlatMap(c(p+l)(Dq{}), func(t any) Bounce {
							return out(false)(t.(Out))
						})
					})
				}
				last := dq[len(dq)-1]
				s, grp := last.F1, last.F2
				var outThenGrp OutGroup = func(h Horizontal) func(Out) Bounce {
					return func(o Out) Bounce {
						return NewCall(func() Bounce {
							return Bounce_FlatMap(out(h)(o), func(t any) Bounce {
								return grp(h)(t.(Out))
							})
						})
					}
				}
				return PrettyPrintPrimitives_Prune(c)(p + l)(append(append(Dq{}, dq[:len(dq)-1]...), rt.T2(s, outThenGrp)))
			}
		}
	})
}

// PrettyPrintPrimitives_Leave is `def leave(c: TreeCont): TreeCont`.
func PrettyPrintPrimitives_Leave(c TreeCont) TreeCont {
	return func(p int) func(Dq) Bounce {
		return func(dq Dq) Bounce {
			if len(dq) == 0 {
				return c(p)(Dq{})
			}
			if len(dq) == 1 {
				grp1 := dq[0].F2
				return NewCall(func() Bounce {
					return Bounce_FlatMap(c(p)(Dq{}), func(t any) Bounce {
						return grp1(true)(t.(Out))
					})
				})
			}
			s1, grp1 := dq[len(dq)-1].F1, dq[len(dq)-1].F2
			s2, grp2 := dq[len(dq)-2].F1, dq[len(dq)-2].F2
			var merged OutGroup = func(h Horizontal) func(Out) Bounce {
				return func(c0 Out) Bounce {
					var inner Out = func(r Remaining) Bounce {
						return NewCall(func() Bounce {
							return Bounce_FlatMap(grp1(p <= s1+r)(c0), func(t any) Bounce {
								return t.(Out)(r)
							})
						})
					}
					return NewCall(func() Bounce { return grp2(h)(inner) })
				}
			}
			return c(p)(append(append(Dq{}, dq[:len(dq)-2]...), rt.T2(s2, merged)))
		}
	}
}

// PrettyPrintPrimitives_Prune is `def prune(c: TreeCont): TreeCont`.
func PrettyPrintPrimitives_Prune(c TreeCont) TreeCont {
	return func(p int) func(Dq) Bounce {
		return func(dq Dq) Bounce {
			return NewDone(func(r Remaining) Bounce {
				if len(dq) == 0 {
					return NewCall(func() Bounce {
						return Bounce_FlatMap(c(p)(Dq{}), func(t any) Bounce {
							return t.(Out)(r)
						})
					})
				}
				s, grp := dq[0].F1, dq[0].F2
				if p > s+r {
					return NewCall(func() Bounce {
						return Bounce_FlatMap(PrettyPrintPrimitives_Prune(c)(p)(dq[1:]), func(t any) Bounce {
							return Bounce_FlatMap(grp(false)(t.(Out)), func(t2 any) Bounce {
								return t2.(Out)(r)
							})
						})
					})
				}
				return NewCall(func() Bounce {
					return Bounce_FlatMap(c(p)(dq), func(t any) Bounce {
						return t.(Out)(r)
					})
				})
			})
		}
	}
}

// PrettyPrintPrimitives_Step is `def step[A](a: => A): Bounce[A]`.
func PrettyPrintPrimitives_Step[A any](a func() A) Bounce {
	return NewCall(func() Bounce { return NewDone(a()) })
}

// PrettyPrintPrimitives_Nil is `def nil: Cont`. Its function literal captures nothing, so upstream always yields the
// same object and `dl == nil` in <@> is an identity test. Go cannot compare functions, hence the document is the Go
// nil value; contApply gives it its meaning.
var PrettyPrintPrimitives_Nil Cont

// contApply is d(iw).
func contApply(d Cont, iw IW) func(TreeCont) Bounce {
	if d == nil {
		return func(c TreeCont) Bounce { return NewDone(c) }
	}
	return d(iw)
}

// PrettyPrintPrimitives_Text is `implicit def text(t: String): Cont`.
func PrettyPrintPrimitives_Text(t string) Cont {
	if t == "" {
		return PrettyPrintPrimitives_Nil
	}
	return func(_ IW) func(TreeCont) Bounce {
		l := layoutLength(t)
		var outText OutGroup = func(_ Horizontal) func(Out) Bounce {
			return func(c Out) Bounce {
				return PrettyPrintPrimitives_Step(func() Out {
					return func(r Remaining) Bounce {
						return NewCall(func() Bounce {
							return Bounce_Map(c(r-l), func(t2 any) any {
								return &layoutSeq{t, t2.(*layoutSeq)}
							})
						})
					}
				})
			}
		}
		return func(c TreeCont) Bounce { return PrettyPrintPrimitives_Scan(l, outText, c) }
	}
}

// PrettyPrintPrimitives_Line is `def line(repl: Layout): Cont`.
func PrettyPrintPrimitives_Line(repl Layout) Cont {
	return func(iw IW) func(TreeCont) Bounce {
		i, w := iw.I, iw.W
		var outLine OutGroup = func(h Horizontal) func(Out) Bounce {
			return func(c Out) Bounce {
				return NewDone(func(r Remaining) Bounce {
					if h {
						return NewCall(func() Bounce {
							return Bounce_Map(c(r-layoutLength(repl)), func(t any) any {
								return &layoutSeq{repl, t.(*layoutSeq)}
							})
						})
					}
					return NewCall(func() Bounce {
						return Bounce_Map(c(w-i), func(t any) any {
							return &layoutSeq{"\n", &layoutSeq{strings.Repeat(" ", i), t.(*layoutSeq)}}
						})
					})
				})
			}
		}
		return func(c TreeCont) Bounce { return PrettyPrintPrimitives_Scan(1, outLine, c) }
	}
}

// PrettyPrintPrimitives_Group is `def group(d: Cont): Cont`.
func PrettyPrintPrimitives_Group(d Cont) Cont {
	return func(iw IW) func(TreeCont) Bounce {
		return func(c TreeCont) Bounce {
			return NewCall(func() Bounce {
				return Bounce_Map(contApply(d, iw)(PrettyPrintPrimitives_Leave(c)), func(t any) any {
					return func(p int) func(Dq) Bounce {
						return func(dq Dq) Bounce {
							var grp OutGroup = func(_ Horizontal) func(Out) Bounce {
								return func(c Out) Bounce { return NewDone(c) }
							}
							return t.(TreeCont)(p)(append(append(Dq{}, dq...), rt.T2(p, grp)))
						}
					}
				})
			})
		}
	}
}

// PrettyPrintPrimitives_Nest is `def nest(j: Indent, d: Cont): Cont`.
func PrettyPrintPrimitives_Nest(j int, d Cont) Cont {
	return func(iw IW) func(TreeCont) Bounce {
		return contApply(d, IW{I: iw.I + j, W: iw.W})
	}
}

// PrettyPrintPrimitives_Pretty is `def pretty(w: Width, d: Cont): Layout`.
func PrettyPrintPrimitives_Pretty(w int, d Cont) Layout {
	var end TreeCont = func(_ int) func(Dq) Bounce {
		return func(_ Dq) Bounce {
			return PrettyPrintPrimitives_Step(func() Out {
				return func(_ Remaining) Bounce { return NewDone((*layoutSeq)(nil)) }
			})
		}
	}
	res := Bounce_FlatMap(contApply(d, IW{I: 0, W: w})(end), func(t any) Bounce {
		return Bounce_FlatMap(t.(TreeCont)(0)(Dq{}), func(t2 any) Bounce {
			return t2.(Out)(w)
		})
	})
	var sb strings.Builder
	for l := Bounce_RunT(res).(*layoutSeq); l != nil; l = l.tail {
		sb.WriteString(l.head)
	}
	return sb.String()
}

// ---- FastPrettyPrinterBase

// PrettyPrintable is FastPrettyPrinterBase#PrettyPrintable: toDoc.
type PrettyPrintable interface {
	ToDoc() Cont
}

// FastPrettyPrinterBase is the trait with the document combinators.
type FastPrettyPrinterBase interface {
	PrettyPrintPrimitives
	Is_FastPrettyPrinterBase()
	DefaultIndent() int
	DefaultWidth() int
	AnyToPrettyPrintable(a any) PrettyPrintable
	String(s string) Cont
	Char(c rune) Cont
	Any(a any) Cont
	Folddoc(ds []Cont, f func(Cont, Cont) Cont) Cont
	Ssep(ds []Cont, sep Cont) Cont
	Lsep(ds []Cont, sep Cont) Cont
	Value(v any) Cont
	Surround(d Cont, b Cont) Cont
	Braces(d Cont) Cont
	Parens(d Cont) Cont
	Brackets(d Cont) Cont
	Space() Cont
	Linebreak() Cont
	Line2() Cont
}

// FastPrettyPrinterBaseBase implements FastPrettyPrinterBase.
type FastPrettyPrinterBaseBase struct {
	PrettyPrintPrimitivesBase
}

func (*FastPrettyPrinterBaseBase) Is_FastPrettyPrinterBase() {}

// DefaultIndent: default indentation is four spaces.
func (*FastPrettyPrinterBaseBase) DefaultIndent() int { return 4 }

// DefaultWidth: default layout width is 75 characters.
func (*FastPrettyPrinterBaseBase) DefaultWidth() int  { return 75 }

// PrettyPrintable_ToDoc is the default body `def toDoc: Cont = value(this)`, for a PrettyPrintable of the given printer.
func PrettyPrintable_ToDoc(self PrettyPrintable, printer FastPrettyPrinterBase) Cont {
	return printer.Value(self)
}

// PrettyPrintableImpl is the anonymous PrettyPrintable built by anyToPrettyPrintable.
type PrettyPrintableImpl struct {
	printer FastPrettyPrinterBase
	a       any
}

func (p *PrettyPrintableImpl) ToDoc() Cont { return p.printer.Value(p.a) }

// AnyToPrettyPrintable is implicit def anyToPrettyPrintable(a: Any): PrettyPrintable.
func (b *FastPrettyPrinterBaseBase) AnyToPrettyPrintable(a any) PrettyPrintable {
	return &PrettyPrintableImpl{printer: b.Self().(FastPrettyPrinterBase), a: a}
}

// String is `def string(s: String): Cont`.
func (b *FastPrettyPrinterBaseBase) String(s string) Cont {
	if s == "" {
		return PrettyPrintPrimitives_Nil
	}
	if s[0] == '\n' {
		return ContCat(b.Line2(), b.String(s[1:]))
	}
	if i := strings.Index(s, "\n"); i != -1 {
		return ContCat(b.Text(s[:i]), b.String(s[i:]))
	}
	return b.Text(s)
}

// Char is `implicit def char(c: Char): Cont`.
func (b *FastPrettyPrinterBaseBase) Char(c rune) Cont {
	if c == '\n' {
		return b.Line2()
	}
	return b.Text(string(c))
}

// Any is `def any(a: Any): Cont`.
func (b *FastPrettyPrinterBaseBase) Any(a any) Cont {
	if a == nil {
		return b.Text("null")
	}
	// case Nil => "Nil"
	if xs, ok := rt.AsSeq(a); ok && len(xs) == 0 {
		return b.Text("Nil")
	}
	// case (l, r) => any(l) <+> "->" <+> any(r)
	if p, ok := a.(rt.Product); ok && p.ProductPrefix() == "" && len(p.ProductElements()) == 2 {
		es := p.ProductElements()
		return ContPlus(ContPlus(b.Any(es[0]), b.Text("->")), b.Any(es[1]))
	}
	// case None => "None"
	if o, ok := a.(interface{ IsDefined() bool }); ok {
		if !o.IsDefined() {
			return b.Text("None")
		}
	}
	// case s: String => char('"') <> text(s) <> char('"')
	if s, ok := a.(string); ok {
		return ContCat(ContCat(b.Char('"'), b.Text(s)), b.Char('"'))
	}
	// case _ => a.toDoc (i.e. value(a))
	return b.Value(a)
}

func (b *FastPrettyPrinterBaseBase) Folddoc(ds []Cont, f func(Cont, Cont) Cont) Cont {
	if len(ds) == 0 {
		return PrettyPrintPrimitives_Nil
	}
	r := ds[0]
	for _, d := range ds[1:] {
		r = f(r, d)
	}
	return r
}

func (b *FastPrettyPrinterBaseBase) Ssep(ds []Cont, sep Cont) Cont {
	return b.Folddoc(ds, func(x, y Cont) Cont { return ContCat(ContCat(x, sep), y) })
}

func (b *FastPrettyPrinterBaseBase) Lsep(ds []Cont, sep Cont) Cont {
	if len(ds) == 0 {
		return PrettyPrintPrimitives_Nil
	}
	return ContCat(b.Linebreak(), b.Folddoc(ds, func(x, y Cont) Cont { return ContCatLinebreak(ContCat(x, sep), y) }))
}

func (b *FastPrettyPrinterBaseBase) Value(v any) Cont {
	if v == nil {
		return b.Text("null")
	}
	return b.String(rt.Str(v))
}

func (b *FastPrettyPrinterBaseBase) Surround(d Cont, br Cont) Cont {
	return ContCat(ContCat(br, d), br)
}

func (b *FastPrettyPrinterBaseBase) Braces(d Cont) Cont {
	return ContCat(ContCat(b.Char('{'), d), b.Char('}'))
}

func (b *FastPrettyPrinterBaseBase) Parens(d Cont) Cont {
	return ContCat(ContCat(b.Char('('), d), b.Char(')'))
}

func (b *FastPrettyPrinterBaseBase) Brackets(d Cont) Cont {
	return ContCat(ContCat(b.Char('['), d), b.Char(']'))
}

func (b *FastPrettyPrinterBaseBase) Space() Cont { return b.Char(' ') }

func (b *FastPrettyPrinterBaseBase) Linebreak() Cont { return b.Line("\n") }

func (b *FastPrettyPrinterBaseBase) Line2() Cont { return b.Line(" ") }

// ContCat is ContOps.<>.
func ContCat(dl, dr Cont) Cont {
	return func(iw IW) func(TreeCont) Bounce {
		return func(c TreeCont) Bounce {
			return NewCall(func() Bounce {
				return Bounce_FlatMap(contApply(dr, iw)(c), func(t any) Bounce {
					return contApply(dl, iw)(t.(TreeCont))
				})
			})
		}
	}
}

// ContPlus is ContOps.<+>.
func ContPlus(dl, dr Cont) Cont {
	return ContCat(ContCat(dl, PrettyPrintPrimitives_Text(" ")), dr)
}

// ContCatLinebreak is ContOps.<@>.
func ContCatLinebreak(dl, dr Cont) Cont {
	if dl == nil {
		return dr
	}
	if dr == nil {
		return dl
	}
	return ContCat(ContCat(dl, PrettyPrintPrimitives_Line(" ")), dr)
}

// ContOps is the implicit class ContOps(dl: Cont).
type ContOps struct {
	dl Cont
}

func NewContOps(dl Cont) *ContOps { return &ContOps{dl: dl} }

func (c *ContOps) LtGt(dr Cont) Cont     { return ContCat(c.dl, dr) }
func (c *ContOps) LtPlusGt(dr Cont) Cont { return ContPlus(c.dl, dr) }
func (c *ContOps) LtAtGt(dr Cont) Cont   { return ContCatLinebreak(c.dl, dr) }

// Associativity and Fixity for pretty printing.
type Associativity interface {
	Is_Associativity()
}

type AssociativityBase struct{ rt.SelfHolder }

func (*AssociativityBase) Is_Associativity() {}

type LeftAssociativeT struct {
	AssociativityBase
	_ byte
}

var LeftAssociative = newLeftAssociativeT()

func newLeftAssociativeT() *LeftAssociativeT {
	x := &LeftAssociativeT{}
	x.InitSelf(x)
	return x
}

func (*LeftAssociativeT) ProductPrefix() string  { return "LeftAssociative" }
func (*LeftAssociativeT) ProductElements() []any { return nil }

type RightAssociativeT struct {
	AssociativityBase
	_ byte
}

var RightAssociative = newRightAssociativeT()

func newRightAssociativeT() *RightAssociativeT {
	x := &RightAssociativeT{}
	x.InitSelf(x)
	return x
}

func (*RightAssociativeT) ProductPrefix() string  { return "RightAssociative" }
func (*RightAssociativeT) ProductElements() []any { return nil }

type NonAssociativeT struct {
	AssociativityBase
	_ byte
}

var NonAssociative = newNonAssociativeT()

func newNonAssociativeT() *NonAssociativeT {
	x := &NonAssociativeT{}
	x.InitSelf(x)
	return x
}

func (*NonAssociativeT) ProductPrefix() string  { return "NonAssociative" }
func (*NonAssociativeT) ProductElements() []any { return nil }

// Fixity is the abstract class Fixity.
type Fixity interface {
	Is_Fixity()
}

type FixityBase struct{ rt.SelfHolder }

func (*FixityBase) Is_Fixity() {}

type PrefixT struct {
	FixityBase
	_ byte
}

var Prefix = newPrefixT()

func newPrefixT() *PrefixT {
	x := &PrefixT{}
	x.InitSelf(x)
	return x
}

func (*PrefixT) ProductPrefix() string  { return "Prefix" }
func (*PrefixT) ProductElements() []any { return nil }

type PostfixT struct {
	FixityBase
	_ byte
}

var Postfix = newPostfixT()

func newPostfixT() *PostfixT {
	x := &PostfixT{}
	x.InitSelf(x)
	return x
}

func (*PostfixT) ProductPrefix() string  { return "Postfix" }
func (*PostfixT) ProductElements() []any { return nil }

// Infix is case class Infix(assoc: Associativity) extends Fixity.
type Infix struct {
	FixityBase
	assoc Associativity
}

func NewInfix(assoc Associativity) *Infix {
	x := &Infix{assoc: assoc}
	x.InitSelf(x)
	return x
}

func (x *Infix) Assoc() Associativity   { return x.assoc }
func (*Infix) ProductPrefix() string    { return "Infix" }
func (x *Infix) ProductElements() []any { return []any{x.assoc} }

// PrettyExpression is the marker trait PrettyExpression.
type PrettyExpression interface {
	Is_PrettyExpression()
}

type PrettyExpressionBase struct{}

func (*PrettyExpressionBase) Is_PrettyExpression() {}

// PrettyOperatorExpression is trait PrettyOperatorExpression extends PrettyExpression.
type PrettyOperatorExpression interface {
	PrettyExpression
	Is_PrettyOperatorExpression()
	Priority() int
	Fixity() Fixity
}

// PrettyBinaryExpression is trait PrettyBinaryExpression extends PrettyOperatorExpression.
// Exp is a subtype of PrettyExpression, so Left/Right return Exp (Go has no narrower returns).
type PrettyBinaryExpression interface {
	PrettyOperatorExpression
	Is_PrettyBinaryExpression()
	Left() Exp
	Op() string
	Right() Exp
}

// PrettyUnaryExpression is trait PrettyUnaryExpression extends PrettyOperatorExpression.
type PrettyUnaryExpression interface {
	PrettyOperatorExpression
	Is_PrettyUnaryExpression()
	Op() string
	Exp2() PrettyExpression
}

// BracketPrettyPrinter is the trait BracketPrettyPrinter extends FastPrettyPrinterBase.
type BracketPrettyPrinter interface {
	FastPrettyPrinterBase
	ToParenDoc(e PrettyExpression) Cont
	Bracket(inner PrettyOperatorExpression, outer PrettyOperatorExpression, side Associativity) Cont
	Noparens(inner PrettyOperatorExpression, outer PrettyOperatorExpression, side Associativity) bool
}

// BracketPrettyPrinterBase implements BracketPrettyPrinter.
type BracketPrettyPrinterBase struct {
	FastPrettyPrinterBaseBase
}

func (*BracketPrettyPrinterBase) Is_BracketPrettyPrinter() {}

// Bracket: uses to implement the paper algo, if sees that it has to be bracketed, brackets else not.
func (b *BracketPrettyPrinterBase) Bracket(inner PrettyOperatorExpression, outer PrettyOperatorExpression, side Associativity) Cont {
	pr := b.Self().(BracketPrettyPrinter)
	d := pr.ToParenDoc(inner)
	if pr.Noparens(inner, outer, side) {
		return d
	}
	return pr.Parens(d)
}

// Noparens: decides whether parentheses are needed.
func (b *BracketPrettyPrinterBase) Noparens(inner PrettyOperatorExpression, outer PrettyOperatorExpression, side Associativity) bool {
	pi := inner.Priority()
	po := outer.Priority()
	if pi > po {
		return true
	}
	fi := inner.Fixity()
	fo := outer.Fixity()
	switch side.(type) {
	case *LeftAssociativeT:
		if _, ok := fi.(*PostfixT); ok {
			return true
		}
		if infi, ok := fi.(*Infix); ok {
			if _, ok := infi.Assoc().(*LeftAssociativeT); ok {
				if info, ok2 := fo.(*Infix); ok2 {
					if _, ok3 := info.Assoc().(*LeftAssociativeT); ok3 {
						return pi == po
					}
				}
			}
		}
	case *RightAssociativeT:
		if _, ok := fi.(*PrefixT); ok {
			return true
		}
		if infi, ok := fi.(*Infix); ok {
			if _, ok := infi.Assoc().(*RightAssociativeT); ok {
				if info, ok2 := fo.(*Infix); ok2 {
					if _, ok3 := info.Assoc().(*RightAssociativeT); ok3 {
						return pi == po
					}
				}
			}
		}
	case *NonAssociativeT:
		return rt.Equal(fi, fo)
	}
	return false
}

// FastPrettyPrinterT is the Silver pretty printer: object FastPrettyPrinter extends
// FastPrettyPrinterBase with BracketPrettyPrinter.
type FastPrettyPrinterT struct {
	BracketPrettyPrinterBase
	uninitialized rt.Lazy[Cont]
}

// FastPrettyPrinter is the singleton value of object FastPrettyPrinter.
var FastPrettyPrinter = newFastPrettyPrinterT()

func newFastPrettyPrinterT() *FastPrettyPrinterT {
	x := &FastPrettyPrinterT{}
	x.InitSelf(x)
	return x
}

func (*FastPrettyPrinterT) DefaultIndent() int { return 2 }

func (x *FastPrettyPrinterT) Uninitialized() Cont {
	return x.uninitialized.Get(func() Cont { return x.Value("<not initialized>") })
}

func (x *FastPrettyPrinterT) Text(t string) Cont { return PrettyPrintPrimitives_Text(t) }

// Pretty2 is def pretty(n: Node): String.
func (x *FastPrettyPrinterT) Pretty2(n Node) string {
	return x.Pretty(x.DefaultWidth(), x.Show(n))
}

// Show shows any AST node.
func (x *FastPrettyPrinterT) Show(n Node) Cont {
	switch v := n.(type) {
	case Exp:
		return x.ToParenDoc(v)
	case Stmt:
		return x.ShowStmt(v)
	case Type:
		return x.ShowType(v)
	case *Program:
		return x.ShowProgram(v)
	case Member:
		return x.ShowMember(v)
	case AnyLocalVarDecl:
		return x.ShowVar(v)
	case DomainMember:
		return x.ShowDomainMember(v)
	case *Trigger:
		exps := v.Exps()
		return ContPlus(ContPlus(x.Text("{"), x.Ssep(rt.Map1(exps, func(e Exp) Cont { return x.Show(e) }), x.Group(ContCat(x.Char(','), x.Line2())))), x.Text("}"))
	case nil:
		return x.Uninitialized()
	}
	if _, ok := n.(*DummyNodeT); ok {
		return x.Text("DummyNode")
	}
	panic(rt.NewMatchError(n))
}

// ShowProgram shows a program.
func (x *FastPrettyPrinterT) ShowProgram(p *Program) Cont {
	members := rt.Concat(
		rt.Up[Node](p.Domains()),
		rt.Up[Node](p.Fields()),
		rt.Up[Node](p.Functions()),
		rt.Up[Node](p.Predicates()),
		rt.Up[Node](p.Methods()),
		rt.Up[Node](p.Extensions()),
	)
	return ContCatLinebreak(x.ShowComment(p), x.Ssep(rt.Map1(members, func(m Node) Cont { return x.Show(m) }), ContCat(x.Line2(), x.Line2())))
}

// ShowDomainMember shows a domain member.
func (x *FastPrettyPrinterT) ShowDomainMember(m DomainMember) Cont {
	var memberDoc Cont
	switch v := m.(type) {
	case *DomainFunc:
		if v.Unique() {
			memberDoc = ContPlus(x.Text("unique"), x.ShowDomainFunc(v))
		} else {
			memberDoc = x.ShowDomainFunc(v)
		}
	case *NamedDomainAxiom:
		memberDoc = ContPlus(ContPlus(x.Text("axiom"), x.Text(v.Name())), x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(v.Exp()))), x.Line2())))
	case *AnonymousDomainAxiom:
		memberDoc = ContPlus(x.Text("axiom"), x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(v.Exp()))), x.Line2())))
	default:
		panic(rt.NewMatchError(m))
	}
	return ContCatLinebreak(ContCatLinebreak(x.ShowComment(m), x.ShowAnnotation(m, true).GetOrElse(func() Cont { return PrettyPrintPrimitives_Nil })), memberDoc)
}

func (x *FastPrettyPrinterT) ShowDomainFunc(f *DomainFunc) Cont {
	r := ContPlus(ContCat(ContCat(ContPlus(x.Text("function"), x.Text(f.Name())), x.Parens(x.ShowVars(f.FormalArgs()))), x.Text(":")), x.Show(f.Typ()))
	interpretation := PrettyPrintPrimitives_Nil
	if i, ok := f.Interpretation().Unpack(); ok {
		interpretation = ContPlus(x.Text("interpretation"), x.Text("\""+i+"\""))
	}
	return ContPlus(r, interpretation)
}

// ShowMember shows a program member.
func (x *FastPrettyPrinterT) ShowMember(m Member) Cont {
	var memberDoc Cont
	switch v := m.(type) {
	case *Field:
		memberDoc = ContPlus(ContCat(ContPlus(x.Text("field"), x.Text(v.Name())), x.Text(":")), x.Show(v.Typ()))
	case *Method:
		pres := v.Pres()
		posts := v.Posts()
		var tPres, aPres, tPosts, aPosts []Exp
		for _, e := range pres {
			if _, ok := e.(DecreasesClause); ok {
				tPres = append(tPres, e)
			} else {
				aPres = append(aPres, e)
			}
		}
		for _, e := range posts {
			if _, ok := e.(DecreasesClause); ok {
				tPosts = append(tPosts, e)
			} else {
				aPosts = append(aPosts, e)
			}
		}
		returns := PrettyPrintPrimitives_Nil
		if len(v.FormalReturns()) > 0 {
			returns = PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContPlus(ContCat(x.Line2(), x.Text("returns")), x.Parens(x.ShowVars(rt.Up[AnyLocalVarDecl](v.FormalReturns())))))
		}
		head := PrettyPrintPrimitives_Group(ContCat(ContCat(ContPlus(x.Text("method"), x.Text(v.Name())), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Parens(x.ShowVars(v.FormalArgs())))), returns))
		contracts := PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(ContCat(
			x.ShowContracts("requires", aPres),
			x.ShowContracts("ensures", aPosts)),
			x.ShowDecreasesClauses(rt.Concat(tPres, tPosts))))
		var bodyDoc Cont
		if b, ok := v.Body().Unpack(); ok {
			bodyDoc = x.ShowBlock(b)
		} else {
			bodyDoc = PrettyPrintPrimitives_Nil
		}
		memberDoc = ContCat(ContCat(head, contracts), ContCat(x.Line2(), bodyDoc))
	case *Predicate:
		head := ContCat(ContPlus(x.Text("predicate"), x.Text(v.Name())), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Parens(x.ShowVars(v.FormalArgs()))))
		if body, ok := v.Body().Unpack(); ok {
			memberDoc = ContPlus(head, x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(body))), x.Line2())))
		} else {
			memberDoc = ContPlus(head, PrettyPrintPrimitives_Nil)
		}
	case *Function:
		pres := v.Pres()
		posts := v.Posts()
		var tPres, aPres, tPosts, aPosts []Exp
		for _, e := range pres {
			if _, ok := e.(DecreasesClause); ok {
				tPres = append(tPres, e)
			} else {
				aPres = append(aPres, e)
			}
		}
		for _, e := range posts {
			if _, ok := e.(DecreasesClause); ok {
				tPosts = append(tPosts, e)
			} else {
				aPosts = append(aPosts, e)
			}
		}
		head := ContPlus(x.Text("function"), x.Text(v.Name()))
		head = ContCat(ContCat(head, PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Parens(x.ShowVars(v.FormalArgs())))), x.Text(":"))
		head = ContPlus(head, x.Show(v.Typ()))
		contracts := PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(ContCat(
			x.ShowContracts("requires", aPres),
			x.ShowContracts("ensures", aPosts)),
			x.ShowDecreasesClauses(rt.Concat(tPres, tPosts))))
		var bodyDoc Cont
		if body, ok := v.Body().Unpack(); ok {
			bodyDoc = x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(body))), x.Line2()))
		} else {
			bodyDoc = PrettyPrintPrimitives_Nil
		}
		memberDoc = ContCat(ContCat(ContCat(head, contracts), x.Line2()), bodyDoc)
	case *Domain:
		memberDoc = x.ShowDomain(v)
	case ExtensionMember:
		memberDoc = v.PrettyPrint()
	default:
		panic(rt.NewMatchError(m))
	}
	return ContCatLinebreak(ContCatLinebreak(x.ShowComment(m), x.ShowAnnotation(m, true).GetOrElse(func() Cont { return PrettyPrintPrimitives_Nil })), memberDoc)
}

// ShowContracts shows contracts and uses `name` as the contract name.
func (x *FastPrettyPrinterT) ShowContracts(name string, contracts []Exp) Cont {
	// Upstream prints "<not initialized>" for contracts == null. A nil slice is the empty Seq here, never null.
	return ContCat(x.LineIfSomeNonEmpty([][]any{rt.Up[any](contracts)}, 1), x.Ssep(rt.Map1(contracts, func(c Exp) Cont {
		return ContPlus(x.Text(name), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(c)))
	}), x.Line2()))
}

// ShowDecreasesClauses shows a list of termination measures.
func (x *FastPrettyPrinterT) ShowDecreasesClauses(measures []Exp) Cont {
	return ContCat(x.LineIfSomeNonEmpty([][]any{rt.Up[any](measures)}, 1), x.Ssep(rt.Map1(measures, func(c Exp) Cont {
		return PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(c))
	}), x.Line2()))
}

// LineIfSomeNonEmpty is lineIfSomeNonEmpty[T](s: Seq[T]*)(implicit n: Int = 1).
// Returns n lines if at least one of the given sequences is non-empty, and an empty document otherwise.
func (x *FastPrettyPrinterT) LineIfSomeNonEmpty(ss [][]any, n int) Cont {
	allEmpty := true
	for _, s := range ss {
		if len(s) > 0 {
			allEmpty = false
			break
		}
	}
	if allEmpty {
		return PrettyPrintPrimitives_Nil
	}
	r := PrettyPrintPrimitives_Nil
	for i := 1; i <= n; i++ {
		r = ContCat(r, x.Line2())
	}
	return r
}

// ShowVars shows a list of formal arguments.
func (x *FastPrettyPrinterT) ShowVars(vars []AnyLocalVarDecl) Cont {
	return x.Ssep(rt.Map1(vars, func(v AnyLocalVarDecl) Cont { return x.ShowVar(v) }), x.Group(ContCat(x.Char(','), x.Line2())))
}

// ShowVar shows a variable name with the type of the variable.
func (x *FastPrettyPrinterT) ShowVar(v AnyLocalVarDecl) Cont {
	switch l := v.(type) {
	case *LocalVarDecl:
		return ContPlus(ContCat(x.Text(l.Name()), x.Text(":")), x.ShowType(l.Typ()))
	case *UnnamedLocalVarDecl:
		return x.ShowType(l.Typ())
	}
	panic(rt.NewMatchError(v))
}

// ShowDomain shows a user-defined domain.
func (x *FastPrettyPrinterT) ShowDomain(d *Domain) Cont {
	typVars := PrettyPrintPrimitives_Nil
	if len(d.TypVars()) > 0 {
		typVars = ContCat(ContCat(x.Text("["), x.Ssep(rt.Map1(d.TypVars(), func(t *TypeVar) Cont { return x.Show(t) }), ContCat(x.Char(','), x.Space()))), x.Text("]"))
	}
	interpretations := PrettyPrintPrimitives_Nil
	if is, ok := d.Interpretations().Unpack(); ok {
		interpretations = ContPlus(x.Text("interpretation"), x.Parens(x.Ssep(rt.Map1(is.Entries(), func(i rt.Tuple2[string, string]) Cont {
			return ContPlus(ContCat(x.Text(i.F1), x.Text(":")), x.Text("\""+i.F2+"\""))
		}), ContCat(x.Char(','), x.Space()))))
	}
	r := ContPlus(ContCat(ContPlus(x.Text("domain"), x.Text(d.Name())), typVars), interpretations)
	members := rt.Concat(rt.Up[Node](d.Functions()), rt.Up[Node](d.Axioms()))
	return ContPlus(r, x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(ContCat(x.Line2(), x.Line2()), x.Ssep(rt.Map1(members, func(m Node) Cont { return x.Show(m) }), ContCat(x.Line2(), x.Line2())))), x.Line2())))
}

// ShowType shows a type.
func (x *FastPrettyPrinterT) ShowType(typ Type) Cont {
	switch v := typ.(type) {
	case *BoolT:
		return x.Text("Bool")
	case *IntT:
		return x.Text("Int")
	case *RefT:
		return x.Text("Ref")
	case *PermT:
		return x.Text("Perm")
	case *InternalTypeObjT:
		return x.Text("InternalType")
	case *WandT:
		return x.Text("$WandType")
	case *SeqType:
		return ContCat(x.Text("Seq"), x.Brackets(x.Show(v.ElementType())))
	case *SetType:
		return ContCat(x.Text("Set"), x.Brackets(x.Show(v.ElementType())))
	case *MultisetType:
		return ContCat(x.Text("Multiset"), x.Brackets(x.Show(v.ElementType())))
	case *MapType:
		return ContCat(x.Text("Map"), x.Brackets(ContCat(ContCat(x.Show(v.KeyType()), x.Text(",")), x.Show(v.ValueType()))))
	case *TypeVar:
		return x.Text(v.Name())
	case *DomainType:
		typArgs := rt.Map1(v.TypeParameters(), func(t *TypeVar) Cont {
			return x.Show(v.TypVarsMap().GetOrElse(t, func() Type { return t }))
		})
		if len(typArgs) > 0 {
			return ContCat(x.Text(v.DomainName()), x.Brackets(x.Ssep(typArgs, ContCat(x.Char(','), x.Space()))))
		}
		return x.Text(v.DomainName())
	case *BackendType:
		return x.Text(v.ViperName())
	case ExtensionType:
		return v.PrettyPrint()
	}
	panic(rt.NewMatchError(typ))
}

// ShowBlock shows some node inside square braces (with nesting).
func (x *FastPrettyPrinterT) ShowBlock(stmt Stmt) Cont {
	if sq, ok := stmt.(*Seqn); ok {
        // Source Seqn extractor binds the explicit constructor field,
        // not the derived lazy Scope.scopedDecls (which visits plugins).
        scopedDecls:=sq.ScopedSeqnDeclarations()
		locals := rt.CollectType[*LocalVarDecl](scopedDecls)
		var nonEmpty []Stmt
		for _, s := range sq.Ss() {
			if s2, ok := s.(*Seqn); ok {
				if len(s2.Ss()) > 0 || len(s2.ScopedSeqnDeclarations()) > 0 || !prettySourceCommentEmpty(s2.Info()) {
					nonEmpty = append(nonEmpty, s)
				}
			} else {
				nonEmpty = append(nonEmpty, s)
			}
		}
		docs := []Cont{}
		for _, l := range locals {
			docs = append(docs, ContPlus(x.Text("var"), x.ShowVar(l)))
		}
		for _, s := range nonEmpty {
			docs = append(docs, x.Show(s))
		}
		return x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(
			x.LineIfSomeNonEmpty([][]any{rt.Up[any](scopedDecls), rt.Up[any](nonEmpty)}, 1),
			x.Ssep(docs, x.Line2()))), x.Line2()))
	}
	return x.Braces(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.ShowStmt(stmt))))
}

// ShowStmt shows a statement.
func (x *FastPrettyPrinterT) ShowStmt(stmt Stmt) Cont {
	var stmtDoc Cont
	switch v := stmt.(type) {
	case *NewStmt:
		fnames := rt.Map1(v.Fields(), func(f *Field) Cont { return x.Value(f.Name()) })
		stmtDoc = ContCat(ContPlus(ContPlus(x.Show(v.Lhs()), x.Text(":=")), x.Text("new(")), ContCat(x.Ssep(fnames, ContCat(x.Char(','), x.Space())), x.Text(")")))
	case *LocalVarAssign:
		stmtDoc = ContPlus(ContPlus(x.Show(v.Lhs()), x.Text(":=")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Rhs())))
	case *FieldAssign:
		stmtDoc = ContPlus(ContPlus(x.Show(v.Lhs()), x.Text(":=")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Rhs())))
	case *Fold:
		stmtDoc = ContPlus(x.Text("fold"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Acc())))
	case *Unfold:
		stmtDoc = ContPlus(x.Text("unfold"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Acc())))
	case *Package:
		stmtDoc = ContPlus(ContPlus(x.Text("package"), x.Show(v.Wand())), x.ShowBlock(v.ProofScript()))
	case *Apply:
		stmtDoc = ContPlus(x.Text("apply"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Exp())))
	case *Inhale:
		stmtDoc = ContPlus(x.Text("inhale"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Exp())))
	case *Assume:
		stmtDoc = ContPlus(x.Text("assume"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Exp())))
	case *Exhale:
		stmtDoc = ContPlus(x.Text("exhale"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Exp())))
	case *Assert:
		stmtDoc = ContPlus(x.Text("assert"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Exp())))
	case *MethodCall:
		args := rt.Map1(v.Args(), func(a Exp) Cont { return x.Show(a) })
		call := ContCat(x.Text(v.MethodName()), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Parens(x.Ssep(args, x.Group(ContCat(x.Char(','), x.Line2()))))))
		if len(v.Targets()) == 0 {
			stmtDoc = call
		} else {
			tg := rt.Map1(v.Targets(), func(t *LocalVar) Cont { return x.Show(t) })
			stmtDoc = ContPlus(ContPlus(x.Ssep(tg, ContCat(x.Char(','), x.Space())), x.Text(":=")), call)
		}
	case *Seqn:
		scopedDecls := v.ScopedSeqnDeclarations()
		if len(scopedDecls) > 0 {
			locals := rt.CollectType[*LocalVarDecl](scopedDecls)
			var nonEmpty []Stmt
			for _, s := range v.Ss() {
				if s2, ok := s.(*Seqn); ok {
					if len(s2.Ss()) > 0 || len(s2.ScopedSeqnDeclarations()) > 0 || !prettySourceCommentEmpty(s2.Info()) {
						nonEmpty = append(nonEmpty, s)
					}
				} else {
					nonEmpty = append(nonEmpty, s)
				}
			}
			if len(v.Ss()) == 0 && len(locals) == 0 {
				stmtDoc = PrettyPrintPrimitives_Nil
			} else {
				docs := []Cont{}
				for _, l := range locals {
					docs = append(docs, ContPlus(x.Text("var"), x.ShowVar(l)))
				}
				for _, s := range nonEmpty {
					docs = append(docs, x.Show(s))
				}
				stmtDoc = x.Braces(ContCat(PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(
					x.LineIfSomeNonEmpty([][]any{rt.Up[any](scopedDecls), rt.Up[any](v.Ss())}, 1),
					x.Ssep(docs, x.Line2()))), x.Line2()))
			}
		} else {
			locals := rt.CollectType[*LocalVarDecl](scopedDecls)
			if len(v.Ss()) == 0 && len(locals) == 0 && prettySourceCommentEmpty(v.Info()) {
				stmtDoc = PrettyPrintPrimitives_Nil
			} else {
				var stmtsToShow []Stmt
				for _, s := range v.Ss() {
					if s2, ok := s.(*Seqn); ok && prettySourceCommentEmpty(s2.Info()) && len(s2.Ss()) == 0 && len(s2.ScopedDecls()) == 0 {
						continue
					}
					stmtsToShow = append(stmtsToShow, s)
				}
				docs := []Cont{}
				for _, l := range locals {
					docs = append(docs, ContPlus(x.Text("var"), x.ShowVar(l)))
				}
				for _, s := range stmtsToShow {
					docs = append(docs, x.Show(s))
				}
				stmtDoc = x.Ssep(docs, x.Line2())
			}
		}
	case *While:
		var tMeasures, actualInvs []Exp
		for _, e := range v.Invs() {
			if _, ok := e.(DecreasesClause); ok {
				tMeasures = append(tMeasures, e)
			} else {
				actualInvs = append(actualInvs, e)
			}
		}
		head := ContCat(ContPlus(x.Text("while"), x.Parens(x.Show(v.Cond()))),
			PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.ShowContracts("invariant", actualInvs), x.ShowDecreasesClauses(tMeasures))))
		stmtDoc = ContCat(ContPlus(head, x.LineIfSomeNonEmpty([][]any{rt.Up[any](v.Invs())}, 1)), x.ShowBlock(v.Body()))
	case *If:
		stmtDoc = ContCat(ContPlus(ContPlus(x.Text("if"), x.Parens(x.Show(v.Cond()))), x.ShowBlock(v.Thn())), x.ShowElse(v.Els()))
	case *Label:
		stmtDoc = ContCat(ContPlus(x.Text("label"), x.Text(v.Name())), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.ShowContracts("invariant", v.Invs())))
	case *Goto:
		stmtDoc = ContPlus(x.Text("goto"), x.Text(v.Target()))
	case *LocalVarDeclStmt:
		stmtDoc = ContPlus(x.Text("var"), x.ShowVar(v.Decl()))
	case *Quasihavoc:
		if v.Lhs().IsDefined() {
			stmtDoc = ContCat(ContPlus(ContPlus(x.Text("quasihavoc"), x.Show(v.Lhs().Get())), ContCat(x.Text("==>"), x.Space())), x.Show(v.Exp()))
		} else {
			stmtDoc = ContPlus(x.Text("quasihavoc"), x.Show(v.Exp()))
		}
	case *Quasihavocall:
		r := ContPlus(x.Text("quasihavocall"), x.Ssep(rt.Map1(v.Vars(), func(d *LocalVarDecl) Cont { return x.Show(d) }), ContCat(x.Char(','), x.Space())))
		r = ContPlus(r, x.Text("::"))
		if v.Lhs().IsDefined() {
			r = ContCat(ContPlus(r, ContPlus(x.Show(v.Lhs().Get()), ContCat(x.Text("==>"), x.Space()))), x.Show(v.Exp()))
		} else {
			r = ContPlus(r, x.Show(v.Exp()))
		}
		stmtDoc = r
	case ExtensionStmt:
		stmtDoc = v.PrettyPrint()
	case nil:
		return x.Uninitialized() // showComment and showAnnotation yield nil for null
	default:
		panic(rt.NewMatchError(stmt))
	}
	return ContCatLinebreak(ContCatLinebreak(x.ShowComment(stmt), x.ShowAnnotation(stmt, true).GetOrElse(func() Cont { return PrettyPrintPrimitives_Nil })), stmtDoc)
}

// ShowElse renders an else branch.
func (x *FastPrettyPrinterT) ShowElse(els Stmt) Cont {
	switch v := els.(type) {
	case *Seqn:
		if len(v.Ss()) == 0 && len(v.ScopedSeqnDeclarations()) == 0 {
			return PrettyPrintPrimitives_Nil
		}
		if len(v.Ss()) == 1 && len(v.ScopedSeqnDeclarations()) == 0 {
			return x.ShowElse(v.Ss()[0])
		}
	case *If:
		return ContCat(ContPlus(ContPlus(ContPlus(PrettyPrintPrimitives_Nil, x.Text("elseif")), x.Parens(x.Show(v.Cond()))), x.ShowBlock(v.Thn())), x.ShowElse(v.Els()))
	}
	return ContPlus(ContPlus(PrettyPrintPrimitives_Nil, x.Text("else")), x.ShowBlock(els))
}

// The actual selected Seqn comment emptiness guard. The retained
// source List is never projected to the ordinary []string API.
func prettySourceCommentEmpty(info Info)bool{
    if HasScopedSourceAnnotationRoot(info){
        comments,known:=sourceAnnotationCommentListOf(info)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source PrettyPrinter comment emptiness"})}
        return comments==sourceCommentNil
    }
    return len(info.Comment())==0
}

// ShowComment outputs the comments attached to n if there is at least one.
func (x *FastPrettyPrinterT) ShowComment(n Infoed) Cont {
	if n == nil {
		return PrettyPrintPrimitives_Nil
	}
    info:=n.Info()
    if HasScopedSourceAnnotationRoot(info){
        // Actual selected immutable Nil or singleton List. The source
        // List.map callback is demanded before the separator, and the
        // singleton Cont sequence is consumed only by ssep/folddoc.
        comments,known:=sourceAnnotationCommentListOf(info)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source PrettyPrinter comment List"})}
        if comments==sourceCommentNil{return PrettyPrintPrimitives_Nil}
        c:=comments.head
        doc:=PrettyPrintPrimitives_Nil
        if c!=""{doc=ContPlus(x.Text("//"),x.Text(c))}
        return x.Ssep([]Cont{doc},x.Line2())
    }
	comment := info.Comment()
	if len(comment) > 0 {
		docs := []Cont{}
		for _, c := range comment {
			if c == "" {
				docs = append(docs, PrettyPrintPrimitives_Nil)
			} else {
				docs = append(docs, ContPlus(x.Text("//"), x.Text(c)))
			}
		}
		return x.Ssep(docs, x.Line2())
	}
	return PrettyPrintPrimitives_Nil
}

// ShowAnnotation outputs the annotation of n if there is one.
func (x *FastPrettyPrinterT) ShowAnnotation(n Infoed, breakLines bool) rt.Option[Cont] {
	if n == nil {
		return rt.None[Cont]()
	}
	ai,ok:=Info_GetUniqueInfo[*AnnotationInfo](n.Info()).Unpack()
    if ok&&ai!=nil&&(ai.sourceMap!=nil||ai.sourceOwner!=nil){
        // Selected actual Map1.nonEmpty and single iterator tuple.
        // The Map.map result is a singleton Iterable of Cont (not a Map);
        // its .toSeq is consumed only by ssep, no collection identity
        // escapes. The vector map visits each retained occurrence before
        // text(", ") and parens, and no ordinary Map projection occurs.
        key,values,nilValues,known:=ai.sourceMap1Entry()
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source showAnnotation Map1"})}
        // Source evaluation: char('@') <> key before values.map.
        // Canonical Nil.map is Nil, with no callback/demand on a Vector.
        prefix:=ContCat(x.Char('@'),x.Text(key))
        count:=0
        if nilValues==nil{count=values.Len()}
        var vs []Cont
        if count!=0{vs=make([]Cont,0,count)}
        for i:=0;i<count;i++{
            v,known:=values.SourceBackendAnnotationValueAt(i)
            if !known||!utf8.ValidString(v){panic(SourceAnnotationInfoUnavailable{Stage:"source showAnnotation Vector element"})}
            vs=append(vs,x.Text(fmt.Sprintf("\"%s\"",v)))
        }
        doc:=ContCat(prefix,x.Parens(x.Ssep(vs,x.Text(", "))))
        // Original if only demands the selected separator.
        var sep Cont
        if breakLines{sep=x.Line2()}else{sep=x.Space()}
        return rt.Some(x.Ssep([]Cont{doc},sep))
    }
    if ok && ai.Values().NonEmpty() {
		docs := []Cont{}
		for _, kv := range ai.Values().Entries() {
			vs := rt.Map1(kv.F2, func(v string) Cont { return x.Text(fmt.Sprintf("\"%s\"", v)) })
			docs = append(docs, ContCat(ContCat(x.Char('@'), x.Text(kv.F1)), x.Parens(x.Ssep(vs, x.Text(", ")))))
		}
		sep := x.Space()
		if breakLines {
			sep = x.Line2()
		}
		return rt.Some(x.Ssep(docs, sep))
	}
	return rt.None[Cont]()
}

// ToParenDoc pretty-prints an expression, inserting as few parentheses as possible.
func (x *FastPrettyPrinterT) ToParenDoc(e PrettyExpression) Cont {
	var res Cont
	switch v := e.(type) {
	case *IntLit:
		res = x.Value(v.I())
	case BoolLit:
		res = x.Value(v.Value())
	case *NullLit:
		res = x.Value(nil)
	case *RefLit:
		res = x.Text(v.Name())
	case *BackendValueLit:
		res = x.Text(v.Value())
	case AbstractLocalVar:
		res = x.Text(v.Name())
	case *FieldAccess:
		res = ContCat(ContCat(x.Show(v.Rcv()), x.Text(".")), x.Text(v.Field().Name()))
	case *PredicateAccess:
		params := rt.Map1(v.Args2(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text(v.PredicateName()), x.Parens(x.Ssep(params, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *Unfolding:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCat(ContPlus(ContPlus(x.Text("unfolding"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Acc()))), x.Text("in")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(v.Body()))))))
	case *Applying:
		res = x.Parens(ContCat(ContPlus(ContPlus(x.Text("applying"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Show(v.Wand()))), x.Text("in")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(v.Body())))))
	case *Asserting:
		res = x.Parens(ContCat(ContPlus(ContPlus(x.Text("asserting"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), x.Parens(x.Show(v.A())))), x.Text("in")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(v.Body())))))
	case *Old:
		res = ContCat(x.Text("old"), x.Parens(x.Show(v.Exp())))
	case *LabelledOld:
		res = ContCat(ContCat(x.Text("old"), x.Brackets(x.Text(v.OldLabel()))), x.Parens(x.Show(v.Exp())))
	case *DebugLabelledOld:
		res = ContCat(ContCat(x.Text("old"), x.Brackets(x.Text(v.OldLabel()))), x.Parens(x.Show(v.Exp())))
	case *Let:
		binding := ContCat(ContPlus(ContPlus(x.Text("let"), x.Text(v.Variable().Name())), x.Text("==")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Parens(x.Show(v.Exp())))))
		res = x.Parens(ContCat(ContPlus(binding, x.Text("in")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCat(x.Line2(), x.Show(v.Body())))))
	case *CondExp:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCat(ContPlus(x.Show(v.Cond()), x.Text("?")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCatLinebreak(ContPlus(ContCat(x.Line2(), x.Show(v.Thn())), x.Text(":")), x.Show(v.Els()))))))
	case *Exists:
		trig := PrettyPrintPrimitives_Nil
		if len(v.Triggers()) > 0 {
			trig = ContCat(x.Space(), x.Ssep(rt.Map1(v.Triggers(), func(t *Trigger) Cont { return x.Show(t) }), x.Space()))
		}
		res = x.Parens(ContCat(ContPlus(ContPlus(x.Text("exists"), x.ShowVars(rt.Up[AnyLocalVarDecl](v.Variables()))), x.Text("::")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContPlus(trig, x.Show(v.Exp())))))
	case *Forall:
		trig := PrettyPrintPrimitives_Nil
		if len(v.Triggers()) > 0 {
			trig = ContCat(x.Line2(), x.Ssep(rt.Map1(v.Triggers(), func(t *Trigger) Cont { return x.Show(t) }), x.Line2()))
		}
		res = PrettyPrintPrimitives_Group(x.Parens(ContCat(ContPlus(ContPlus(x.Text("forall"), x.ShowVars(rt.Up[AnyLocalVarDecl](v.Variables()))), x.Text("::")), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContCatLinebreak(trig, x.Show(v.Exp()))))))
	case *ForPerm:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCat(x.Text("forperm"), PrettyPrintPrimitives_Nest(x.DefaultIndent(), ContPlus(ContPlus(ContPlus(ContCat(x.Line2(), x.ShowVars(rt.Up[AnyLocalVarDecl](v.Variables()))), x.Brackets(x.Show(v.Resource()))), x.Text("::")), x.Show(v.Exp()))))))
	case *InhaleExhaleExp:
		res = PrettyPrintPrimitives_Group(x.Brackets(ContCatLinebreak(ContCat(x.Show(v.In()), x.Char(',')), x.Show(v.Ex()))))
	case *WildcardPerm:
		res = x.Text("wildcard")
	case *FullPerm:
		res = x.Text("write")
	case *NoPerm:
		res = x.Text("none")
	case *EpsilonPerm:
		res = x.Text("epsilon")
	case *CurrentPerm:
		res = ContCat(x.Text("perm"), x.Parens(x.Show(v.Res())))
	case *MagicWand:
		res = x.ShowPrettyBinaryExp(v)
	// [2018-10-09 Malte] Here to prevent the next case from matching, which would result in
	// infinite recursion. See the comment in viper.silver.ast.utility.Nodes.subnodes for details.
	case AccessPredicate:
		res = ContCat(x.Text("acc"), x.Parens(ContPlus(ContCat(x.Show(v.Loc()), x.Char(',')), x.Show(v.Perm()))))
	case *FuncApp:
		args := rt.Map1(v.Args(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text(v.Funcname()), x.Parens(x.Ssep(args, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *DomainFuncApp:
		args := rt.Map1(v.Args(), func(a Exp) Cont { return x.Show(a) })
		inner := ContCat(x.Text(v.Funcname()), x.Parens(x.Ssep(args, x.Group(ContCat(x.Char(','), x.Line2())))))
		if v.TypVarMap().NonEmpty() {
			res = x.Parens(ContPlus(ContCat(inner, x.Char(':')), x.Show(v.Typ())))
		} else {
			res = inner
		}
	case *BackendFuncApp:
		args := rt.Map1(v.Args(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text(v.BackendFuncName()), x.Parens(x.Ssep(args, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *EmptySeq:
		res = ContCat(ContCat(x.Text("Seq["), x.ShowType(v.ElemTyp())), x.Text("]()"))
	case *ExplicitSeq:
		elems := rt.Map1(v.Elems(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text("Seq"), x.Parens(x.Ssep(elems, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *RangeSeq:
		res = ContCat(ContCat(ContCat(x.Text("["), x.Show(v.Low())), x.Text("..")), ContCat(x.Show(v.High()), x.Text(")")))
	case *SeqIndex:
		if seq, ok := v.S().(PrettyOperatorExpression); ok {
			res = ContCat(x.Bracket(seq, v, LeftAssociative), x.Brackets(x.Show(v.Idx())))
		} else {
			res = ContCat(x.Show(v.S()), x.Brackets(x.Show(v.Idx())))
		}
	case *SeqTake:
		if seq, ok := v.S().(PrettyOperatorExpression); ok {
			res = ContCat(x.Bracket(seq, v, LeftAssociative), x.Brackets(ContCat(x.Text(".."), x.Show(v.N()))))
		} else {
			res = ContCat(x.Show(v.S()), x.Brackets(ContCat(x.Text(".."), x.Show(v.N()))))
		}
	case *SeqDrop:
		if st, ok := v.S().(*SeqTake); ok {
			if seq, ok2 := st.S().(PrettyOperatorExpression); ok2 {
				res = ContCat(x.Bracket(seq, v, LeftAssociative), x.Brackets(ContCat(ContCat(x.Show(v.N()), x.Text("..")), x.Show(st.N()))))
			} else {
				res = ContCat(x.Show(st.S()), x.Brackets(ContCat(ContCat(x.Show(v.N()), x.Text("..")), x.Show(st.N()))))
			}
		} else {
			res = ContCat(x.Show(v.S()), x.Brackets(ContCat(x.Show(v.N()), x.Text(".."))))
		}
	case *SeqUpdate:
		res = ContCat(x.Show(v.S()), PrettyPrintPrimitives_Group(x.Brackets(ContCatLinebreak(ContPlus(x.Show(v.Idx()), x.Text(":=")), x.Show(v.Elem())))))
	case *SeqLength:
		res = x.Surround(x.Show(v.S()), x.Char('|'))
	case *SeqContains:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Elem()), x.Text("in")), x.Show(v.S()))))
	case *EmptySet:
		res = ContCat(ContCat(x.Text("Set["), x.ShowType(v.ElemTyp())), x.Text("]()"))
	case *ExplicitSet:
		elems := rt.Map1(v.Elems(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text("Set"), x.Parens(x.Ssep(elems, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *EmptyMultiset:
		res = ContCat(ContCat(x.Text("Multiset["), x.ShowType(v.ElemTyp())), x.Text("]()"))
	case *ExplicitMultiset:
		elems := rt.Map1(v.Elems(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text("Multiset"), x.Parens(x.Ssep(elems, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *AnySetUnion:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Left()), x.Text("union")), x.Show(v.Right()))))
	case *AnySetIntersection:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Left()), x.Text("intersection")), x.Show(v.Right()))))
	case *AnySetSubset:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Left()), x.Text("subset")), x.Show(v.Right()))))
	case *AnySetMinus:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Left()), x.Text("setminus")), x.Show(v.Right()))))
	case *AnySetContains:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Elem()), x.Text("in")), x.Show(v.S()))))
	case *AnySetCardinality:
		res = x.Surround(x.Show(v.S()), x.Char('|'))
	case *EmptyMap:
		res = ContCat(ContCat(x.Text("Map"), x.Brackets(ContCat(ContCat(x.ShowType(v.KeyType()), x.Text(",")), x.ShowType(v.ValueType())))), x.Text("()"))
	case *ExplicitMap:
		elems := rt.Map1(v.Elems(), func(a Exp) Cont { return x.Show(a) })
		res = ContCat(x.Text("Map"), x.Parens(x.Ssep(elems, x.Group(ContCat(x.Char(','), x.Line2())))))
	case *Maplet:
		res = ContPlus(ContPlus(x.Show(v.Key()), x.Text(":=")), x.Show(v.Value()))
	case *MapLookup:
		res = ContCat(x.Show(v.Base()), x.Brackets(x.Show(v.Key())))
	case *MapContains:
		res = PrettyPrintPrimitives_Group(x.Parens(ContCatLinebreak(ContPlus(x.Show(v.Key()), x.Text("in")), x.Show(v.Base()))))
	case *MapCardinality:
		res = x.Surround(x.Show(v.Base()), x.Char('|'))
	case *MapUpdate:
		res = ContCat(x.Show(v.Base()), PrettyPrintPrimitives_Group(x.Brackets(ContCatLinebreak(ContPlus(x.Show(v.Key()), x.Text(":=")), x.Show(v.Value())))))
	case *MapDomain:
		res = ContCat(x.Text("domain"), x.Parens(x.Show(v.Base())))
	case *MapRange:
		res = ContCat(x.Text("range"), x.Parens(x.Show(v.Base())))
	case *DebugPermMin:
		res = ContCat(x.Text("min"), x.Parens(ContPlus(ContCat(x.Show(v.Left()), x.Char(',')), x.Show(v.Right()))))
	case PrettyUnaryExpression:
		res = x.ShowPrettyUnaryExp(v)
	case PrettyBinaryExpression:
		res = x.ShowPrettyBinaryExp(v)
	case ExtensionExp:
		res = v.PrettyPrint()
	case nil:
		return x.Uninitialized() // showAnnotation yields None for null
	default:
		panic(rt.NewRuntimeException("unknown expression: class " + rt.JavaClassName("viper.silver.ast", e)))
	}
	annotation := x.ShowAnnotation(e.(Infoed), false)
	if annotation.IsDefined() {
		return ContCatLinebreak(annotation.Get(), x.Parens(res))
	}
	return res
}

// ShowPrettyUnaryExp shows a unary operator expression.
func (x *FastPrettyPrinterT) ShowPrettyUnaryExp(u PrettyUnaryExpression) Cont {
	var ed Cont
	if e, ok := u.Exp2().(PrettyOperatorExpression); ok {
		ed = x.Bracket(e, u, NonAssociative)
	} else {
		ed = x.ToParenDoc(u.Exp2())
	}
	if rt.Equal(u.Fixity(), Prefix) {
		return ContCat(x.Text(u.Op()), ed)
	}
	return ContCat(ed, x.Text(u.Op()))
}

// ShowPrettyBinaryExp shows a binary operator expression.
func (x *FastPrettyPrinterT) ShowPrettyBinaryExp(b PrettyBinaryExpression) Cont {
	var ld Cont
	if l, ok := b.Left().(PrettyOperatorExpression); ok {
		ld = x.Bracket(l, b, LeftAssociative)
	} else {
		ld = x.ToParenDoc(b.Left())
	}
	var rd Cont
	if r, ok := b.Right().(PrettyOperatorExpression); ok {
		rd = x.Bracket(r, b, RightAssociative)
	} else {
		rd = x.ToParenDoc(b.Right())
	}
	return PrettyPrintPrimitives_Group(ContCatLinebreak(ContPlus(ld, x.Text(b.Op())), rd))
}
