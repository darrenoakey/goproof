/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 output/PrettyPrinter.scala (PrettyPrinterBase, the Doc ADT and the
// Oppen-style pretty-printing algorithm) and util/Trampolines.scala.
//
// The Scala is written in continuation-passing style with a trampoline so that deep
// documents do not overflow the stack. The Go port keeps exactly that structure: a
// Trampoline[A] with Done/More/FlatMap, and the same TreeCont/Out/OutGroup types. A Doc
// is its DocCont, as in Scala's `class Doc(val f: DocCont)`.
//
// Naming: Scala operators become method names (<> -> Concat, <+> -> Append, ssep -> Ssep,
// hcat -> Hcat, nest -> Nest, group -> Group, opt -> Opt, brackets -> Brackets, and so on);
// the PrettyPrinter function surface is a package-level API so that callers write
// sourcebase.Text("x") <> ... using a.Concat(b).
package sourcebase

import (
	"fmt"
	"strings"
)

// ---- Trampoline (util/Trampolines.scala) ----

// Trampoline mirrors `sealed abstract class Trampoline[+A]`.
type Trampoline[A any] interface {
	// Resume returns the next thunk or a value; done reports which.
	Resume() (func() Trampoline[A], A, bool)
}

// Done mirrors `case class Done(a)`.
type Done[A any] struct{ Value A }

func (d Done[A]) Resume() (func() Trampoline[A], A, bool) { return nil, d.Value, true }

// More mirrors `case class More(k: () => Trampoline[A])`.
type More[A any] struct{ K func() Trampoline[A] }

func (m More[A]) Resume() (func() Trampoline[A], A, bool) { return m.K, *new(A), false }

// FlatMap mirrors `case class FlatMap(a, f)`.
type FlatMap[A, B any] struct {
	A Trampoline[A]
	F func(A) Trampoline[B]
}

// trampolineStep erases the intermediate type of a bind, not its value's
// type: Done[A] boxes the value even when A is an interface containing nil.
type trampolineStep struct {
	value any
	more  func() trampolineStep
	bind  func(any) trampolineStep
	sub   func() trampolineStep
}

func trampolineStepOf[A any](t Trampoline[A]) trampolineStep {
	if b, ok := t.(interface{ bindStep() trampolineStep }); ok {
		return b.bindStep()
	}
	next, value, done := t.Resume()
	if done {
		return trampolineStep{value: Done[A]{value}}
	}
	return trampolineStep{more: func() trampolineStep { return trampolineStepOf[A](next()) }}
}

func (fm FlatMap[A, B]) bindStep() trampolineStep {
	return trampolineStep{
		sub:  func() trampolineStep { return trampolineStepOf[A](fm.A) },
		bind: func(v any) trampolineStep { return trampolineStepOf[B](fm.F(v.(Done[A]).Value)) },
	}
}

// A linked stack lets the thunk returned by Resume be resumed independently
// without mutating any pending continuations.
type bindFrame struct {
	bind func(any) trampolineStep
	next *bindFrame
}

type trampolineResume[A any] struct {
	step   trampolineStep
	frames *bindFrame
}

func (r trampolineResume[A]) Resume() (func() Trampoline[A], A, bool) {
	step, frames := r.step, r.frames
	for {
		switch {
		case step.sub != nil:
			frames = &bindFrame{step.bind, frames}
			step = step.sub()
		case step.more != nil:
			return func() Trampoline[A] { return trampolineResume[A]{step.more(), frames} }, *new(A), false
		case frames != nil:
			step, frames = frames.bind(step.value), frames.next
		default:
			return nil, step.value.(Done[A]).Value, true
		}
	}
}

func (fm FlatMap[A, B]) Resume() (func() Trampoline[B], B, bool) {
	return (trampolineResume[B]{step: fm.bindStep()}).Resume()
}

// TMap applies a pure function to a trampoline's result.
func TMap[A, B any](t Trampoline[A], f func(A) B) Trampoline[B] {
	return TFlatMap(t, func(a A) Trampoline[B] { return Done[B]{f(a)} })
}

func TFlatMap[A, B any](t Trampoline[A], f func(A) Trampoline[B]) Trampoline[B] {
	return FlatMap[A, B]{t, f}
}

// RunT mirrors `final def runT: A`: iterate resume until a value.
func RunT[A any](t Trampoline[A]) A {
	for {
		k, v, done := t.Resume()
		if done {
			return v
		}
		t = k()
	}
}

// ---- PrettyPrinterTypes (object PrettyPrinterTypes) ----

type Indent = int
type PageWidth = int
type Layout = string

// Range mirrors `case class Range(from: Int, to: Int)`.
type Range struct{ From, To int }

// DocumentLink is `PrettyPrinterTypes.Link`; Link is the doc combinator.
type DocumentLink interface{ isLink() }

// LinkValue mirrors `case class LinkValue(value: Any, to: Range)`.
type LinkValue struct {
	Value any
	To    Range
}

func (LinkValue) isLink() {}

// RangeLink mirrors `case class LinkRange(from: Range, to: Range)`.
type RangeLink struct{ From, To Range }

func (RangeLink) isLink() {}

// Links is `type Links = List[Link]`.
type Links = []DocumentLink

// EmptyLinks mirrors `val emptyLinks`.
func EmptyLinks() Links { return []DocumentLink{} }

// Document mirrors `case class Document(layout: Layout, links: Links)`.
type Document struct {
	Layout Layout
	Links  Links
}

// EmptyDocument mirrors `val emptyDocument = Document("", emptyLinks)`.
func EmptyDocument() Document { return Document{Layout: "", Links: EmptyLinks()} }

// ---- DocOps ----

// Doc mirrors `class Doc(val f: DocCont) extends DocCont with DocOps`.
type Doc struct{ f DocCont }

// Apply mirrors `def apply(iw: IW): TreeCont => Trampoline[TreeCont]`.
func (d Doc) Apply(iw IW) DocStep { return d.f(iw) }

// Concat mirrors `def <>(e: Doc): Doc`.
func (d Doc) Concat(e Doc) Doc {
	return Doc{func(iw IW) DocStep {
		return func(c1 TreeCont) Trampoline[TreeCont] {
			return More[TreeCont]{func() Trampoline[TreeCont] {
				c2 := e.f(iw)(c1)
				return FlatMap[TreeCont, TreeCont]{c2, func(c2 TreeCont) Trampoline[TreeCont] { return d.f(iw)(c2) }}
			}}
		}
	}}
}

// Append mirrors `def <+>(e) = this <> space <> e`.
func (d Doc) Append(e Doc) Doc { return d.Concat(Space()).Concat(e) }

// SoftAppend mirrors `def </>(e) = this <> softline <> e`.
func (d Doc) SoftAppend(e Doc) Doc { return d.Concat(Softline()).Concat(e) }

// SoftBreakAppend mirrors `def <\>(e) = this <> softbreak <> e`.
func (d Doc) SoftBreakAppend(e Doc) Doc { return d.Concat(Softbreak()).Concat(e) }

// LineAppend mirrors `def <@>(e) = this <> line <> e`.
func (d Doc) LineAppend(e Doc) Doc { return d.Concat(Line()).Concat(e) }

// LinebreakAppend mirrors `def <@@>(e) = this <> linebreak <> e`.
func (d Doc) LinebreakAppend(e Doc) Doc { return d.Concat(Linebreak()).Concat(e) }

// AlignLineAppend mirrors `def <%>(e) = align(this <@> e)`.
func (d Doc) AlignLineAppend(e Doc) Doc { return Align(d.LineAppend(e)) }

// AlignLinebreakAppend mirrors `def <%%>(e) = align(this <@@> e)`.
func (d Doc) AlignLinebreakAppend(e Doc) Doc { return Align(d.LinebreakAppend(e)) }

// ---- The algorithm ----

// Entry is `sealed trait Entry`.
type Entry interface{ isEntry() }

type entryMarker struct{}

func (entryMarker) isEntry() {}

// TextEntry mirrors `case class Text(s: String) extends Entry`.
type TextEntry struct {
	entryMarker
	S string
}

// Start mirrors `case class Start(n: AnyRef)`.
type Start struct {
	entryMarker
	N any
}

// StartOffset mirrors `case class StartOffset(o: Int)`.
type StartOffset struct {
	entryMarker
	O int
}

// Finish mirrors `case class Finish(n: AnyRef)`.
type Finish struct {
	entryMarker
	N any
}

// FinishOffset mirrors `case class FinishOffset(o: Int)`.
type FinishOffset struct {
	entryMarker
	O int
}

type Remaining = int
type Horizontal = bool
type Buffer = []Entry
type Out = func(Remaining) Trampoline[Buffer]
type OutGroup = func(Horizontal) func(Out) Trampoline[Out]
type PPosition = int

// GroupEntry is the element of Dq: (PPosition, OutGroup).
type GroupEntry struct {
	S   PPosition
	Grp OutGroup
}

type Dq = []GroupEntry

type IW struct {
	Indent Indent
	Width  PageWidth
}

// TreeCont mirrors `type TreeCont = (PPosition, Dq) => Trampoline[Out]`.
type TreeCont = func(PPosition, Dq) Trampoline[Out]

type DocStep = func(TreeCont) Trampoline[TreeCont]

// DocCont mirrors `type DocCont = IW => TreeCont => Trampoline[TreeCont]`.
type DocCont = func(IW) DocStep

func emptyDq() Dq { return Dq{} }

// Scan mirrors `def scan(l: Width, out: OutGroup)(c: TreeCont): Trampoline[TreeCont]`.
func scan(l PageWidth, out OutGroup, c TreeCont) Trampoline[TreeCont] {
	return More[TreeCont]{func() Trampoline[TreeCont] {
		return Done[TreeCont]{func(p PPosition, dq Dq) Trampoline[Out] {
			if len(dq) == 0 {
				return More[Out]{func() Trampoline[Out] {
					o1 := c(p+l, emptyDq())
					return FlatMap[Out, Out]{o1, func(o1 Out) Trampoline[Out] { return out(false)(o1) }}
				}}
			}
			last := dq[len(dq)-1]
			s, grp := last.S, last.Grp
			n := GroupEntry{s, func(h Horizontal) func(Out) Trampoline[Out] {
				return func(o1 Out) Trampoline[Out] {
					return More[Out]{func() Trampoline[Out] {
						return TFlatMap(out(h)(o1), grp(h))
					}}
				}
			}}
			ndq := append(append(Dq{}, dq[:len(dq)-1]...), n)
			return prune(c)(p+l, ndq)
		}}
	}}
}

// Prune mirrors `def prune(c1: TreeCont): TreeCont`.
func prune(c1 TreeCont) TreeCont {
	return func(p PPosition, dq Dq) Trampoline[Out] {
		return Done[Out]{func(r Remaining) Trampoline[Buffer] {
			if len(dq) == 0 {
				return More[Buffer]{func() Trampoline[Buffer] {
					o := c1(p, emptyDq())
					return FlatMap[Out, Buffer]{o, func(o Out) Trampoline[Buffer] { return o(r) }}
				}}
			}
			head := dq[0]
			s, grp := head.S, head.Grp
			if p > s+r {
				return More[Buffer]{func() Trampoline[Buffer] {
					c2 := prune(c1)(p, dq[1:])
					o := TFlatMap(c2, grp(false))
					return FlatMap[Out, Buffer]{o, func(o Out) Trampoline[Buffer] { return o(r) }}
				}}
			}
			return More[Buffer]{func() Trampoline[Buffer] {
				o := c1(p, dq)
				return FlatMap[Out, Buffer]{o, func(o Out) Trampoline[Buffer] { return o(r) }}
			}}
		}}
	}
}

// Leave mirrors `def leave(c: TreeCont): TreeCont`.
func leave(c TreeCont) TreeCont {
	return func(p PPosition, dq Dq) Trampoline[Out] {
		if len(dq) == 0 {
			return c(p, emptyDq())
		}
		if len(dq) == 1 {
			last := dq[len(dq)-1]
			grp1 := last.Grp
			return More[Out]{func() Trampoline[Out] {
				o1 := c(p, emptyDq())
				return TFlatMap(o1, grp1(true))
			}}
		}
		l1 := dq[len(dq)-1]
		l2 := dq[len(dq)-2]
		s1, grp1 := l1.S, l1.Grp
		s2, grp2 := l2.S, l2.Grp
		n := GroupEntry{s2, func(h Horizontal) func(Out) Trampoline[Out] {
			return func(o1 Out) Trampoline[Out] {
				o3 := func(r Remaining) Trampoline[Buffer] {
					return More[Buffer]{func() Trampoline[Buffer] {
						o2 := grp1(p <= s1+r)(o1)
						return FlatMap[Out, Buffer]{o2, func(o2 Out) Trampoline[Buffer] { return o2(r) }}
					}}
				}
				return More[Out]{func() Trampoline[Out] { return grp2(h)(o3) }}
			}
		}}
		ndq := append(append(Dq{}, dq[:len(dq)-2]...), n)
		return c(p, ndq)
	}
}

// Output mirrors `def output(o: Out, r: Int, entry: Entry): More[Buffer]`.
func output(o Out, r int, entry Entry) Trampoline[Buffer] {
	return More[Buffer]{func() Trampoline[Buffer] {
		buffer := o(r)
		return FlatMap[Buffer, Buffer]{buffer, func(buffer Buffer) Trampoline[Buffer] {
			nb := make(Buffer, 0, len(buffer)+1)
			nb = append(nb, entry)
			nb = append(nb, buffer...)
			return Done[Buffer]{nb}
		}}
	}}
}

// ---- Basic combinators ----

// Text mirrors `implicit def text(t: String): Doc = if (t == "") emptyDoc else insert(t.length, Text(t))`.
func Text(t string) Doc {
	if t == "" {
		return EmptyDoc()
	}
	return insertEntry(layoutLength(t), TextEntry{entryMarker{}, t})
}

// LineWith mirrors `def line(repl: Layout): Doc`.
func LineWith(repl Layout) Doc {
	return Doc{func(iw IW) DocStep {
		i, w := iw.Indent, iw.Width
		width := layoutLength(repl)
		outLine := func(h Horizontal) func(Out) Trampoline[Out] {
			return func(o Out) Trampoline[Out] {
				return Done[Out]{func(r Remaining) Trampoline[Buffer] {
					if h {
						return output(o, r-width, TextEntry{entryMarker{}, repl})
					}
					return output(o, w-i, TextEntry{entryMarker{}, "\n" + strings.Repeat(" ", max(0, i))})
				}}
			}
		}
		return func(c TreeCont) Trampoline[TreeCont] { return scan(width, outLine, c) }
	}}
}

// Line mirrors `def line: Doc = line(" ")`.
func Line() Doc { return LineWith(" ") }

// Linebreak mirrors `def linebreak: Doc = line("")`.
func Linebreak() Doc { return LineWith("") }

// Group mirrors `def group(d: Doc): Doc`.
func Group(d Doc) Doc {
	return Doc{func(iw IW) DocStep {
		return func(c1 TreeCont) Trampoline[TreeCont] {
			return More[TreeCont]{func() Trampoline[TreeCont] {
				c2 := d.f(iw)(leave(c1))
				return TMap(c2, func(next TreeCont) TreeCont {
					return func(p PPosition, dq Dq) Trampoline[Out] {
						n := GroupEntry{p, func(Horizontal) func(Out) Trampoline[Out] { return func(o Out) Trampoline[Out] { return Done[Out]{o} } }}
						ndq := append(append(Dq{}, dq...), n)
						return next(p, ndq)
					}
				})
			}}
		}
	}}
}

// EmptyDoc mirrors `def emptyDoc: Doc`.
func EmptyDoc() Doc {
	return Doc{func(iw IW) DocStep { return func(c TreeCont) Trampoline[TreeCont] { return Done[TreeCont]{c} } }}
}

// Nest mirrors `def nest(d: Doc, j: Indent = defaultIndent): Doc`.
func Nest(d Doc, j Indent) Doc {
	return Doc{func(iw IW) DocStep { return d.f(IW{iw.Indent + j, iw.Width}) }}
}

// Column mirrors `def column(f: Int => Doc): Doc`.
func Column(f func(int) Doc) Doc {
	return Doc{func(iw IW) DocStep {
		return func(c TreeCont) Trampoline[TreeCont] {
			return Done[TreeCont]{func(p PPosition, dq Dq) Trampoline[Out] {
				return Done[Out]{func(r Remaining) Trampoline[Buffer] {
					c1 := f(iw.Width - r).f(iw)(c)
					return TFlatMap(c1, func(next TreeCont) Trampoline[Buffer] {
						return TFlatMap(next(p, dq), func(out Out) Trampoline[Buffer] { return out(r) })
					})
				}}
			}}
		}
	}}
}

// Nesting mirrors `def nesting(f: Int => Doc): Doc`.
func Nesting(f func(int) Doc) Doc {
	return Doc{func(iw IW) DocStep { return f(iw.Indent).f(iw) }}
}

// Link mirrors `def link(n: AnyRef, d: Doc): Doc = insert(0, Start(n)) <> d <> insert(0, Finish(n))`.
func Link(n any, d Doc) Doc {
	return insertEntry(0, Start{entryMarker{}, n}).Concat(d).Concat(insertEntry(0, Finish{entryMarker{}, n}))
}

// LinkRange mirrors `def linkRange(f, t, d)`.
func LinkRange(f, t int, d Doc) Doc {
	return insertEntry(0, StartOffset{entryMarker{}, f}).Concat(d).Concat(insertEntry(0, FinishOffset{entryMarker{}, t}))
}

// layoutLength counts UTF-16 code units, as Scala's String.length does.
func layoutLength(s string) int {
	n := 0
	for _, r := range s {
		n++
		if r > 0xffff {
			n++
		}
	}
	return n
}

// insertEntry mirrors insert for text and link markers.
func insertEntry(l int, entry Entry) Doc {
	return Doc{func(iw IW) DocStep {
		out := func(Horizontal) func(Out) Trampoline[Out] {
			return func(o Out) Trampoline[Out] { return Done[Out]{func(r Remaining) Trampoline[Buffer] { return output(o, r-l, entry) }} }
		}
		return func(c TreeCont) Trampoline[TreeCont] { return scan(l, out, c) }
	}}
}

// ---- Extended operations (PrettyPrinterBase), each mirroring its Scala definition ----

const DefaultIndent = 4
const DefaultWidth = 75

// Pretty mirrors `def pretty(d: Doc, w: Width = defaultWidth): Document`.
func Pretty(d Doc, w PageWidth) Document {
	cend := func(p PPosition, dq Dq) Trampoline[Out] {
		return Done[Out]{func(r Remaining) Trampoline[Buffer] { return Done[Buffer]{Buffer{}} }}
	}
	c := RunT[TreeCont](d.f(IW{0, w})(cend))
	o := RunT[Out](c(0, emptyDq()))
	buffer := RunT[Buffer](o(w))
	return documentFromBuffer(buffer)
}

// documentFromBuffer is the fold in `pretty` that turns Entries into a layout and links.
// Scala's foldLeft state is (links, sourceStarts, targetStarts, offset, layout); links are
// prepended, so the final list is the reverse of the encounter order.
func documentFromBuffer(buffer Buffer) Document {
	links := EmptyLinks()
	var sourceStarts, targetStarts []int
	offset := 0
	var sb strings.Builder
	for _, e := range buffer {
		switch x := e.(type) {
		case Start:
			targetStarts = append([]int{offset}, targetStarts...)
		case StartOffset:
			sourceStarts = append([]int{x.O}, sourceStarts...)
			targetStarts = append([]int{offset}, targetStarts...)
		case Finish:
			links = append([]DocumentLink{LinkValue{x.N, Range{targetStarts[0], offset + 1}}}, links...)
			targetStarts = targetStarts[1:]
		case FinishOffset:
			links = append([]DocumentLink{RangeLink{Range{sourceStarts[0], x.O}, Range{targetStarts[0], offset + 1}}}, links...)
			sourceStarts = sourceStarts[1:]
			targetStarts = targetStarts[1:]
		case TextEntry:
			offset += layoutLength(x.S)
			sb.WriteString(x.S)
		}
	}
	return Document{Layout: sb.String(), Links: links}
}

// LayoutDoc mirrors `def layout(d: Doc, w: Width = defaultWidth): Layout = pretty(d, w).layout`.
func LayoutDoc(d Doc, w PageWidth) Layout { return Pretty(d, w).Layout }

// LinksOf mirrors `def links(d: Doc, w: Width = defaultWidth): Links = pretty(d, w).links`.
func LinksOf(d Doc, w PageWidth) Links { return Pretty(d, w).Links }

// String mirrors `def string(s: String): Doc`, preserving a trailing line break.
func String(s string) Doc {
	if s == "" {
		return EmptyDoc()
	}
	trailing := s[len(s)-1] == '\n'
	out := EmptyDoc()
	for {
		i := strings.IndexAny(s, "\r\n")
		if i == -1 {
			out = out.Concat(Text(s))
			break
		}
		out = out.Concat(Text(s[:i]))
		if s[i] == '\r' && i+1 < len(s) && s[i+1] == '\n' {
			i++
		}
		s = s[i+1:]
		if s == "" {
			if trailing {
				out = out.Concat(Line())
			}
			break
		}
		out = out.Concat(Line())
	}
	return out
}

// Char treats a newline as a break, as Scala’s char combinator does.
func Char(c rune) Doc {
	if c == '\n' {
		return Line()
	}
	return Text(string(c))
}

// Softline mirrors `def softline: Doc = group(line)`.
func Softline() Doc { return Group(Line()) }

// Softbreak mirrors `def softbreak: Doc = group(linebreak)`.
func Softbreak() Doc { return Group(Linebreak()) }

// Spaces mirrors `def spaces(n: Int): Doc = if (n <= 0) emptyDoc else text(" " * n)`.
func Spaces(n int) Doc {
	if n <= 0 {
		return EmptyDoc()
	}
	return Text(strings.Repeat(" ", n))
}

// List mirrors Kiama PrettyPrinterBase.list. Indent is the receiving
// printer's defaultIndent, made explicit in the Go package-level API.
func List[T any](l []T, prefix string, elemToDoc func(T) Doc, sep Doc, sepfn func([]Doc, Doc) Doc, indent Indent) Doc {
	return Seq(l, prefix, elemToDoc, sep, sepfn, indent)
}

// Seq mirrors Kiama PrettyPrinterBase.seq.
func Seq[T any](l []T, prefix string, elemToDoc func(T) Doc, sep Doc, sepfn func([]Doc, Doc) Doc, indent Indent) Doc {
	return Text(prefix).Concat(Arguments(l, elemToDoc, sep, sepfn, indent))
}

// Arguments mirrors Kiama PrettyPrinterBase.arguments. The element mapping
// is completed before invoking the separator combinator.
func Arguments[T any](l []T, elemToDoc func(T) Doc, sep Doc, sepfn func([]Doc, Doc) Doc, indent Indent) Doc {
	docs := make([]Doc, len(l))
	for i, elem := range l {
		docs[i] = elemToDoc(elem)
	}
	return Parens(Group(Nest(sepfn(docs, sep), indent)))
}

// Folddoc mirrors `def folddoc(ds, f) = if (ds.isEmpty) emptyDoc else ds.tail.foldLeft(ds.head)(f)`.
func Folddoc(ds []Doc, f func(Doc, Doc) Doc) Doc {
	if len(ds) == 0 {
		return EmptyDoc()
	}
	out := ds[0]
	for _, x := range ds[1:] {
		out = f(out, x)
	}
	return out
}

// Sep mirrors `def sep(ds: Seq[Doc]): Doc = group(vsep(ds))`.
func Sep(ds []Doc) Doc { return Group(Vsep(ds)) }

// Hsep mirrors `def hsep(ds: Seq[Doc]): Doc = folddoc(ds, (_ <+> _))`.
func Hsep(ds []Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Append(r) }) }

// HsepWith mirrors `def hsep(ds: Seq[Doc], sep: Doc): Doc = folddoc(ds, (_ <> sep <> _))`.
func HsepWith(ds []Doc, sep Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Concat(sep).Concat(r) }) }

// Vsep mirrors `def vsep(ds: Seq[Doc]): Doc = folddoc(ds, (_ <@> _))`.
func Vsep(ds []Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.LineAppend(r) }) }

// VsepWith mirrors `def vsep(ds: Seq[Doc], sep: Doc): Doc = folddoc(ds, (_ <> sep <@> _))`.
func VsepWith(ds []Doc, sep Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Concat(sep).LineAppend(r) }) }

// Fillsep mirrors `def fillsep(ds: Seq[Doc]): Doc = folddoc(ds, (_ </> _))`.
func Fillsep(ds []Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.SoftAppend(r) }) }

// FillsepWith mirrors `def fillsep(ds: Seq[Doc], sep: Doc): Doc = folddoc(ds, (_ <> sep </> _))`.
func FillsepWith(ds []Doc, sep Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Concat(sep).SoftAppend(r) }) }

// Ssep mirrors `def ssep(ds: Seq[Doc], sep: Doc): Doc = folddoc(ds, (_ <> sep <> _))`.
func Ssep(ds []Doc, sep Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Concat(sep).Concat(r) }) }

// Lsep mirrors `def lsep(ds, sep) = if (ds.isEmpty) emptyDoc else linebreak <> folddoc(ds, _ <> sep <@> _)`.
func Lsep(ds []Doc, sep Doc) Doc {
	if len(ds) == 0 {
		return EmptyDoc()
	}
	return Linebreak().Concat(Folddoc(ds, func(l, r Doc) Doc { return l.Concat(sep).LineAppend(r) }))
}

// Lsep2 mirrors `def lsep2(ds, sep) = if (ds.isEmpty) emptyDoc else folddoc(ds, _ <@@> sep <+> _) <> linebreak`.
func Lsep2(ds []Doc, sep Doc) Doc {
	if len(ds) == 0 {
		return EmptyDoc()
	}
	return Folddoc(ds, func(l, r Doc) Doc { return l.LinebreakAppend(sep.Append(r)) }).Concat(Linebreak())
}

// Lterm mirrors `def lterm(ds, term) = if (ds.isEmpty) emptyDoc else linebreak <> folddoc(ds, _ <> term <@> _) <> term`.
func Lterm(ds []Doc, term Doc) Doc {
	if len(ds) == 0 {
		return EmptyDoc()
	}
	return Linebreak().Concat(Folddoc(ds, func(l, r Doc) Doc { return l.Concat(term).LineAppend(r) })).Concat(term)
}

// Cat mirrors `def cat(ds: Seq[Doc]): Doc = group(vcat(ds))`.
func Cat(ds []Doc) Doc { return Group(Vcat(ds)) }

// Hcat mirrors `def hcat(ds: Seq[Doc]): Doc = folddoc(ds, (_ <> _))`.
func Hcat(ds []Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Concat(r) }) }

// Vcat mirrors `def vcat(ds: Seq[Doc]): Doc = folddoc(ds, (_ <@@> _))`.
func Vcat(ds []Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.LinebreakAppend(r) }) }

// Fillcat mirrors `def fillcat(ds) = folddoc(ds, (l, r) => l <> group(linebreak <> r))`.
func Fillcat(ds []Doc) Doc { return Folddoc(ds, func(l, r Doc) Doc { return l.Concat(Group(Linebreak().Concat(r))) }) }

// Sterm mirrors `def sterm(ds: Seq[Doc], term: Doc): Doc = cat(ds map (_ <> term))`.
func Sterm(ds []Doc, term Doc) Doc {
	mapped := make([]Doc, len(ds))
	for i, d := range ds {
		mapped[i] = d.Concat(term)
	}
	return Cat(mapped)
}

// Hang mirrors `def hang(d: Doc, i: Indent = defaultIndent): Doc = align(nest(d, i))`.
func Hang(d Doc, i Indent) Doc { return Align(Nest(d, i)) }

// IndentDoc mirrors `def indent(d: Doc, i: Indent = defaultIndent): Doc = hang(spaces(i) <> d, i)`.
func IndentDoc(d Doc, i Indent) Doc { return Hang(Spaces(i).Concat(d), i) }

// Align mirrors `def align(d: Doc): Doc = column(k => nesting(i => nest(d, k - i)))`.
func Align(d Doc) Doc {
	return Column(func(k int) Doc { return Nesting(func(i int) Doc { return Nest(d, k-i) }) })
}

// Width mirrors `def width(d: Doc, f: Int => Doc): Doc = column(k1 => d <> column(k2 => f(k2 - k1)))`.
func Width(d Doc, f func(int) Doc) Doc {
	return Column(func(k1 int) Doc { return d.Concat(Column(func(k2 int) Doc { return f(k2 - k1) })) })
}

// Padto mirrors `def padto(p: Int, d: Doc): Doc = width(d, w => spaces(p - w))`.
func Padto(p int, d Doc) Doc { return Width(d, func(w int) Doc { return Spaces(p - w) }) }

// Padtobreak mirrors `def padtobreak(p: Int, d: Doc): Doc = width(d, w => if (w > p) nest(linebreak, p) else spaces(p - w))`.
func Padtobreak(p int, d Doc) Doc {
	return Width(d, func(w int) Doc {
		if w > p {
			return Nest(Linebreak(), p)
		}
		return Spaces(p - w)
	})
}

// Value mirrors `def value(v: Any): Doc = link(v, text(v.toString))`.
func Value(v any) Doc { return Link(v, Text(fmt.Sprint(v))) }

// Surround mirrors `def surround(d: Doc, b: Doc): Doc = b <> d <> b`.
func Surround(d, b Doc) Doc { return b.Concat(d).Concat(b) }

// Squotes mirrors `def squotes(d) = surround(d, text("'"))`.
func Squotes(d Doc) Doc { return Surround(d, Text("'")) }

// Dquotes mirrors `def dquotes(d) = surround(d, text("\""))`.
func Dquotes(d Doc) Doc { return Surround(d, Text("\"")) }

// Enclose mirrors `def enclose(l: Doc, d: Doc, r: Doc): Doc = l <> d <> r`.
func Enclose(l, d, r Doc) Doc { return l.Concat(d).Concat(r) }

// Braces mirrors `def braces(d) = enclose(lbrace, d, rbrace)`.
func Braces(d Doc) Doc { return Enclose(Lbrace(), d, Rbrace()) }

// Parens mirrors `def parens(d) = enclose(lparen, d, rparen)`.
func Parens(d Doc) Doc { return Enclose(Lparen(), d, Rparen()) }

// Angles mirrors `def angles(d) = enclose(langle, d, rangle)`.
func Angles(d Doc) Doc { return Enclose(Langle(), d, Rangle()) }

// Brackets mirrors `def brackets(d) = enclose(lbracket, d, rbracket)`; Kiama names the
// literals `[` and `]` directly in that definition.
func Brackets(d Doc) Doc { return Enclose(Text("["), d, Text("]")) }

// Block and Spec are the Gobra-facing names used by Gobra's own pretty printers
// (`block(d)` / `spec(d)` are defined in Gobra's PrettyPrinter traits as
// brackets(group(nest(line <> d))) and braces(group(nest(line <> d)))).
func Block(d Doc) Doc { return Brackets(Group(Nest(Line().Concat(d), DefaultIndent))) }
func Spec(d Doc) Doc  { return Braces(Group(Nest(Line().Concat(d), DefaultIndent))) }

// Opt mirrors `def opt[A](a: Option[A])(f: A => Doc): Doc = if (a.isEmpty) emptyDoc else f(a.get)`.
func Opt[A any](a A, defined bool, f func(A) Doc) Doc {
	if defined {
		return f(a)
	}
	return EmptyDoc()
}

// Named punctuation docs, each mirroring its Scala val.
func Tilde() Doc       { return Text("~") }
func Exclamation() Doc { return Text("!") }
func Atsign() Doc      { return Text("@") }
func Hash() Doc        { return Text("#") }
func Dollar() Doc      { return Text("$") }
func Percent() Doc     { return Text("%") }
func Caret() Doc       { return Text("^") }
func Ampersand() Doc   { return Text("&") }
func Asterisk() Doc    { return Text("*") }
func Lparen() Doc      { return Text("(") }
func Rparen() Doc      { return Text(")") }
func Underscore() Doc  { return Text("_") }
func Plus() Doc        { return Text("+") }
func Backquote() Doc   { return Text("`") }
func Minus() Doc       { return Text("-") }
func Equal() Doc       { return Text("=") }
func Lbrace() Doc      { return Text("{") }
func Rbrace() Doc      { return Text("}") }
func Verticalbar() Doc { return Text("|") }
func Langle() Doc      { return Text("<") }
func Rangle() Doc      { return Text(">") }
func Question() Doc    { return Text("?") }
func Comma() Doc       { return Text(",") }
func Dot() Doc         { return Text(".") }
func Forwslash() Doc   { return Text("/") }
func Space() Doc       { return Text(" ") }
