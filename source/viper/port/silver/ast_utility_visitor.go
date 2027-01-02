// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Visitor.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// VisitorT is the Scala object Visitor: implements various visiting strategies
// that can be applied to trees.
type VisitorT struct{ _ byte }

// Visitor is the singleton value of object Visitor.
var Visitor = &VisitorT{}

// Visit a tree for side-effects

// Visit applies the function `f` to the AST node, then visits all subnodes.
func (v *VisitorT) Visit[N, A any](n N, subs func(N) []N, f rt.PF[N, A]) {
	f(n) // applied only if f is defined at n

	for _, sub := range subs(n) {
		v.Visit(sub, subs, f)
	}
}

// VisitWithContext applies the function `f` to this node (if possible), then visits all
// subnodes. Also carries a context down the tree that can be updated by `f`.
//
// C is the context type; c is the initial context.
func (v *VisitorT) VisitWithContext[N, C any](n N, subs func(N) []N, c C, f func(C) rt.PF[N, C]) {
	fWithContext := f(c)

	newContext := c
	if r, ok := fWithContext(n); ok {
		newContext = r
	}

	for _, sub := range subs(n) {
		v.VisitWithContext(sub, subs, newContext, f)
	}
}

// VisitWithContextManually applies the function `f` to this node (if possible). Subnodes are only
// visited if `f` is not applicable. If subnodes need to be visited when `f`
// is applicable then `f` has to descend manually.
// Also carries a context down the tree that can be updated by `f`.
//
// C is the context type; A is the return type of the visitor function (irrelevant since return
// value is discarded); c is the initial context.
func (v *VisitorT) VisitWithContextManually[N, C, A any](n N, subs func(N) []N, c C, f func(C) rt.PF[N, A]) {
	fWithContext := f(c)
	// Applying the partial function once is isDefinedAt + apply in one step.
	_, isDefined := fWithContext(n)

	if !isDefined {
		for _, sub := range subs(n) {
			v.VisitWithContextManually(sub, subs, c, f)
		}
	}
}

// Visit2 applies the function `f1` to this node, then visits all subnodes,
// and finally applies `f2` to this node.
func (v *VisitorT) Visit2[N, A any](n N, subs func(N) []N, f1 rt.PF[N, A], f2 rt.PF[N, A]) {
	f1(n)

	for _, sub := range subs(n) {
		v.Visit2(sub, subs, f1, f2)
	}

	f2(n)
}

// VisitOpt applies the function `f` to this node, then visits all subnodes if `f`
// returned true.
func (v *VisitorT) VisitOpt[N any](n N, subs func(N) []N, f func(N) bool) {
	if f(n) {
		for _, sub := range subs(n) {
			v.VisitOpt(sub, subs, f)
		}
	}
}

// VisitOpt2 applies the function `f1` to this node node, then visits all subnodes
// if `f1` returned true, and finally applies `f2` to this node.
func (v *VisitorT) VisitOpt2[N, A any](n N, subs func(N) []N, f1 func(N) bool, f2 func(N) A) {
	if f1(n) {
		for _, sub := range subs(n) {
			v.VisitOpt2[N, A](sub, subs, f1, f2)
		}
	}

	f2(n)
}

// Query a tree

// ExistsDefined checks whether the partial function is defined for any of the subnodes.
// This is useful to check if the node contains a subnode of a given type,
// or with a certain property.
func (v *VisitorT) ExistsDefined[N, A any](n N, subs func(N) []N, f rt.PF[N, A]) bool {
	// Scala: visit(n, subs) { case e => if (f.isDefinedAt(e)) return true }; false
	// The non-local return is realised as an early-exit pre-order walk.
	if _, ok := f(n); ok {
		return true
	}
	for _, sub := range subs(n) {
		if v.ExistsDefined(sub, subs, f) {
			return true
		}
	}
	return false
}

// HasSubnode checks whether the parameter is a proper subnode of this node.
func (v *VisitorT) HasSubnode[N any](parent N, toFind N, subs func(N) []N) bool {
	return v.ExistsDefined(parent, subs, func(found N) (struct{}, bool) {
		return struct{}{}, rt.Equal(any(found), any(toFind)) && !rt.Equal(any(found), any(parent))
	})
}

// DeepCollect is a generalisation of Scala's collect, which applies not just to the list
// of nodes ns, but also to all those transitively traversed via `subs`.
//
// Subnodes of nodes for which `f` is defined are traversed as well. More
// precisely, children of a given `parent` are traversed before `f` is applied
// to the parent itself.
// For example, if `f` is defined for `A(_)` and for `B()`, and if `f` is
// used to perform a deep collect over the structure `X(B(), Y(), A(B()))`,
// then the result will be the sequence `[B(), A(B()), B()]`, where the
// second `B()` in the sequence is the one that is nested inside `A(B())`.
//
// N is the node type; R is the resulting value type; ns is the list of original nodes;
// subs returns the children of a given node; f is the partial function to compute desired values.
func (v *VisitorT) DeepCollect[N, R any](ns []N, subs func(N) []N, f rt.PF[N, R]) []R {
	return rt.FlatMap(ns, func(node N) []R {
		return v.ReduceTree[N, []R](node, subs, func(n N, vs [][]R) []R {
			if r, ok := f(n); ok {
				return rt.Concat([]R{r}, rt.Flatten(vs))
			}
			return rt.Flatten(vs)
		})
	})
}

// ShallowCollect is similar to `deepCollect`, but each node from `ns` is traversed top to
// bottom, and the children of a parent are only visited if `f` is *not*
// defined for the parent.
//
// For example, if `f` is defined for `A(_)` and for `B()`, and if `f` is
// used to perform a shallow collect over the structure `X(B(), Y(), A(B()))`,
// then the result will be the sequence `[B(), A(B())]` (in contrast to the
// sequence returned by `deepCollect`).
//
// N is the node type; R is the resulting value type; ns is the list of original nodes;
// subs returns the children of a given node; f is the partial function to compute desired values.
func (v *VisitorT) ShallowCollect[N, R any](ns []N, subs func(N) []N, f rt.PF[N, R]) []R {
	// The pattern `if (f isDefinedAt n) f(n) else default(n)` is inefficient,
	// see the ScalaDoc comments for PartialFunction. Instead, one should use
	// applyOrElse (and methods implemented on top of it). However, this makes
	// the code less elegant and slightly harder to read.
	//
	// The code below is conceptually equivalent to
	//   ns.flatMap((node: N) =>
	//     if (f.isDefinedAt(node)) Seq(f(node))
	//     else shallowCollect(subs(node), subs)(f))
	var shallowCollect func(ns []N) []R
	shallowCollect = func(ns []N) []R {
		return rt.FlatMap(ns, func(node N) []R {
			if r, ok := f(node); ok {
				return []R{r}
			}
			return shallowCollect(subs(node))
		})
	}
	return shallowCollect(ns)
}

// Find finds the first node where `f` applies and returns the result of that
// application (if exists).
func (v *VisitorT) Find[N, R any](n N, subs func(N) []N, f rt.PF[N, R]) rt.Option[R] {
	// Scala: visit(n, subs) { case n1 => result = fLifted(n1); if (result.nonEmpty) return result }; None
	// The non-local return is realised as an early-exit pre-order walk.
	if r, ok := f(n); ok {
		return rt.Some(r)
	}
	for _, sub := range subs(n) {
		if res := v.Find(sub, subs, f); res.IsDefined() {
			return res
		}
	}
	return rt.None[R]()
}

// Reduce a tree to a value

// ReduceTree applies the function `f` to the node and the results of the subnodes.
func (v *VisitorT) ReduceTree[N, R any](n N, subs func(N) []N, f func(N, []R) R) R {
	var subResults []R
	for _, sub := range subs(n) {
		subResults = append(subResults, v.ReduceTree(sub, subs, f))
	}

	return f(n, subResults)
}

// ReduceWithContext is a more powerful version of `reduceTree` that also carries a context argument
// through the tree.
func (v *VisitorT) ReduceWithContext[N, C, R any](n N, subs func(N) []N, context C, enter func(N, C) C, combine func(N, C, []R) R) R {
	newContext := enter(n, context)
	var subResults []R
	for _, sub := range subs(n) {
		subResults = append(subResults, v.ReduceWithContext(sub, subs, newContext, enter, combine))
	}

	return combine(n, context, subResults)
}
