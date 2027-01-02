/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 attribution/Decorators.scala: atRoot, down, downErr, downOpt.
// `chain` depends on Tree.prev / Tree.lastChild relations and is translated with the
// Tree implementation batch. Scala's `T ==> U` (a partial function) is a Go function
// returning (value, defined).
package sourcebase

import "fmt"

// Decorators mirrors `class Decorators[T, R](tree: Tree[T, R])`, with T = the tree's node
// type. The `attribution` val and its import are the package-level Attr factory.
type Decorators[T any] struct {
	tree *Tree[T]
}

func NewDecorators[T any](tree *Tree[T]) *Decorators[T] {
	return &Decorators[T]{tree: tree}
}

// PartialFunc is Scala's `T ==> U`.
type PartialFunc[T any, U any] func(T) (U, bool)

// AtRoot mirrors `atRoot[U](a) = down[U](a)(PartialFunction.empty)`: a is defined at the
// root only; every other node takes the root's value.
func AtRoot[T any, U any](d *Decorators[T], a func(T) U) *CachedAttribute[T, U] {
	return Down(d, a, func(T) (U, bool) { var zero U; return zero, false })
}

// Down mirrors `down[U](default: T => U)(a: T ==> U)`: a's value at the nearest ancestor
// (including t) where a is defined, else default(t). Cached.
func Down[T any, U any](d *Decorators[T], defaultf func(T) U, a PartialFunc[T, U]) *CachedAttribute[T, U] {
	var dattr *CachedAttribute[T, U]
	dattr = AttrWithName[T, U]("down", func(t T) U {
		if u, defined := a(t); defined {
			return u
		}
		// `case tree.parent(p) => dattr(p)`: the parent relation relates t to exactly
		// its parent when t is not the root.
		if parents := d.tree.Parent().Apply(t); len(parents) == 1 {
			return dattr.Apply(parents[0])
		}
		return defaultf(t)
	})
	return dattr
}

// DownDefault mirrors `down[U](default: => U)(a)`: a by-name constant default.
func DownDefault[T any, U any](d *Decorators[T], defaultf func() U, a PartialFunc[T, U]) *CachedAttribute[T, U] {
	return Down(d, func(T) U { return defaultf() }, a)
}

// DownErr mirrors `downErr[U](a) = down[U]((_ : T) => sys.error("downErr: function is not defined on path to root"))(a)`.
func DownErr[T any, U any](d *Decorators[T], a PartialFunc[T, U]) *CachedAttribute[T, U] {
	return Down(d, func(t T) U {
		panic("downErr: function is not defined on path to root")
	}, a)
}

// Option is Scala's Option[U] as a value: Defined false is None.
type Option[U any] struct {
	Value   U
	Defined bool
}

// DownOpt mirrors `downOpt[U](a) = down[Option[U]](None)(a andThen (Some(_)))`.
func DownOpt[T any, U any](d *Decorators[T], a PartialFunc[T, U]) *CachedAttribute[T, Option[U]] {
	return Down(d, func(T) Option[U] { return Option[U]{} }, func(t T) (Option[U], bool) {
		if u, defined := a(t); defined {
			return Option[U]{Value: u, Defined: true}, true
		}
		return Option[U]{}, false
	})
}

// Chain mirrors `case class Chain[U](in, out) extends (T => U)`: apply is out.
type Chain[U any, T any] struct {
	In  func(T) U
	Out func(T) U
}

// Apply mirrors `def apply(t: T): U = out(t)`.
func (c Chain[U, T]) Apply(t T) U { return c.Out(t) }

// idf mirrors the default partial function `f => { case t => f(t) }`.
func idf[U any, T any](f func(T) U) PartialFunc[T, U] {
	return func(t T) (U, bool) { return f(t), true }
}

// Chain mirrors `chain[U](inupdate = idf, outupdate = idf)`: a thread of `in` values
// flowing down and `out` values flowing back up over the previous/parent and last-child
// relations. in(t) is inupdate at t, else: the previous sibling's out, else the parent's
// in, else an error at the root. out(t) is outupdate at t, else the last child's out,
// else in(t). Both are cached attributes, as in Kiama.
func NewChain[T any, U any](d *Decorators[T], inupdate func(func(T) U) PartialFunc[T, U], outupdate func(func(T) U) PartialFunc[T, U]) Chain[U, T] {
	var in, out *CachedAttribute[T, U]
	errorAt := func(t T) U {
		in.memo.Reset()
		out.memo.Reset()
		panic(fmt.Sprintf("chain root of tree reached at %v", t))
	}
	indflt := func(t T) U {
		if prev := d.tree.Prev().Apply(t); len(prev) == 1 {
			return out.Apply(prev[0])
		}
		if parent := d.tree.Parent().Apply(t); len(parent) == 1 {
			return in.Apply(parent[0])
		}
		return errorAt(t)
	}
	infunc := inupdate(indflt)
	in = AttrWithName[T, U]("chain.in", func(t T) U {
		if u, defined := infunc(t); defined {
			return u
		}
		return indflt(t)
	})
	outdflt := func(t T) U {
		if last := d.tree.LastChild().Apply(t); len(last) == 1 {
			return out.Apply(last[0])
		}
		return in.Apply(t)
	}
	outfunc := outupdate(outdflt)
	out = AttrWithName[T, U]("chain.out", func(t T) U {
		if u, defined := outfunc(t); defined {
			return u
		}
		return outdflt(t)
	})
	return Chain[U, T]{In: func(t T) U { return in.Apply(t) }, Out: func(t T) U { return out.Apply(t) }}
}

// ChainDefault mirrors `chain[U]()` with both updates at their defaults.
func ChainDefault[T any, U any](d *Decorators[T]) Chain[U, T] {
	return NewChain[T, U](d, idf[U, T], idf[U, T])
}
