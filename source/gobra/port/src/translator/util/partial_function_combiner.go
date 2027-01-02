// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra translator/util/PartialFunctionCombiner.scala.
package util

import (
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
)

// PartialFunction carries the observable operations of Scala's PartialFunction.
// NewPartialFunction keeps IsDefinedAt guard-only and separate from its case body. The legacy
// rt.PF adapter used for non-Typ hooks cannot represent that distinction and must not be used for Typ.
// Apply is the virtual apply. It does not consult IsDefinedAt; outside the
// domain it raises whatever the source raises (MatchError, None.get, Violation).
//   - ApplyOrElse returns the result where defined, otherwise the fallback's.
//   - Lift corresponds to the Scala virtual lift method; SafeCombiner obtains it once
//     at construction. Its bool distinguishes None from Some even when Y is nil.
type PartialFunction[X, Y any] interface {
	IsDefinedAt(X) bool
	Apply(X) Y
	ApplyOrElse(x X, fallback func(X) Y) Y
	Lift() func(X) (Y, bool)
}

// NewPartialFunction builds a partial function from its guard and its body.
// isDefinedAt must not run the body. apply is the direct body and must itself raise
// the source error outside the domain: rt.NewMatchError for a case literal.
func NewPartialFunction[X, Y any](isDefinedAt func(X) bool, apply func(X) Y) PartialFunction[X, Y] {
	return &partialFunction[X, Y]{isDefinedAt: isDefinedAt, apply: apply}
}

type partialFunction[X, Y any] struct {
	isDefinedAt func(X) bool
	apply       func(X) Y
}

func (p *partialFunction[X, Y]) IsDefinedAt(x X) bool { return p.isDefinedAt(x) }

func (p *partialFunction[X, Y]) Apply(x X) Y { return p.apply(x) }

func (p *partialFunction[X, Y]) ApplyOrElse(x X, fallback func(X) Y) Y {
	if p.isDefinedAt(x) {
		return p.apply(x)
	}
	return fallback(x)
}

func (p *partialFunction[X, Y]) Lift() func(X) (Y, bool) { return liftPartialFunction[X, Y](p) }

// liftPartialFunction is Scala PartialFunction.Lifted: one virtual ApplyOrElse whose
// fallback records that x is outside the domain. A nil result of the body stays Some(nil).
func liftPartialFunction[X, Y any](p PartialFunction[X, Y]) func(X) (Y, bool) {
	return func(x X) (Y, bool) {
		defined := true
		y := p.ApplyOrElse(x, func(X) Y {
			defined = false
			var none Y
			return none
		})
		return y, defined
	}
}

// EmptyPartialFunction is Scala PartialFunction.empty.
func EmptyPartialFunction[X, Y any]() PartialFunction[X, Y] {
	return NewPartialFunction(
		func(X) bool { return false },
		func(x X) Y { panic(rt.NewMatchError(x)) },
	)
}

// PartialFunctionOrElse is Scala `f1 orElse f2`: f1 where defined, otherwise f2.
func PartialFunctionOrElse[X, Y any](f1, f2 PartialFunction[X, Y]) PartialFunction[X, Y] {
	return &partialFunctionOrElse[X, Y]{f1: f1, f2: f2}
}

type partialFunctionOrElse[X, Y any] struct{ f1, f2 PartialFunction[X, Y] }

func (p *partialFunctionOrElse[X, Y]) IsDefinedAt(x X) bool {
	return p.f1.IsDefinedAt(x) || p.f2.IsDefinedAt(x)
}

// Apply is f1.applyOrElse(x, f2): outside both domains f2's own error is raised.
func (p *partialFunctionOrElse[X, Y]) Apply(x X) Y { return p.f1.ApplyOrElse(x, p.f2.Apply) }

func (p *partialFunctionOrElse[X, Y]) ApplyOrElse(x X, fallback func(X) Y) Y {
	return p.f1.ApplyOrElse(x, func(x X) Y { return p.f2.ApplyOrElse(x, fallback) })
}

func (p *partialFunctionOrElse[X, Y]) Lift() func(X) (Y, bool) { return liftPartialFunction[X, Y](p) }

type PartialFunctionMatch[Y any] struct {
	Value Y
	Index int
}

type SafeCombiner[X, Y any] struct {
	funcs []PartialFunction[X,Y]
	lifted []func(X) (Y, bool)
	selectResult func(X, []PartialFunctionMatch[Y]) (Y, bool)
	combination *PartialFunctionCombination[X,Y]
}

func NewSafeCombiner[X, Y any](funcs []PartialFunction[X,Y], selectResult func(X, []PartialFunctionMatch[Y]) (Y, bool)) *SafeCombiner[X,Y] {
	c := &SafeCombiner[X,Y]{
		funcs: append([]PartialFunction[X,Y](nil), funcs...),
		lifted: make([]func(X) (Y, bool), len(funcs)),
		selectResult: selectResult,
	}
	for i, f := range c.funcs {
		c.lifted[i] = f.Lift()
	}
	c.combination = &PartialFunctionCombination[X,Y]{combiner: c}
	return c
}

func (c *SafeCombiner[X,Y]) UnapplySeq(a X) []Y {
	out := []Y{}
	for _, f := range c.lifted {
		if value, ok := f(a); ok {
			out = append(out, value)
		}
	}
	return out
}

func (c *SafeCombiner[X,Y]) SafeApply(a X) []PartialFunctionMatch[Y] {
	out := []PartialFunctionMatch[Y]{}
	for idx, f := range c.lifted {
		if value, ok := f(a); ok {
			out = append(out, PartialFunctionMatch[Y]{Value: value, Index: idx})
		}
	}
	return out
}

func (c *SafeCombiner[X,Y]) Combination() *PartialFunctionCombination[X,Y] { return c.combination }

type PartialFunctionCombination[X, Y any] struct { combiner *SafeCombiner[X,Y] }

func (p *PartialFunctionCombination[X,Y]) Unapply(a X) (Y, bool) {
	return p.combiner.selectResult(a, p.combiner.SafeApply(a))
}

func (p *PartialFunctionCombination[X,Y]) Lift() func(X) (Y, bool) { return p.Unapply }

func (p *PartialFunctionCombination[X,Y]) IsDefinedAt(x X) bool {
	for _, f := range p.combiner.funcs {
		if f.IsDefinedAt(x) {
			return true
		}
	}
	return false
}

func (p *PartialFunctionCombination[X,Y]) Apply(x X) Y {
	if value, ok := p.Unapply(x); ok {
		return value
	}
	panic(rt.NewNoSuchElementException("None.get"))
}

func (p *PartialFunctionCombination[X,Y]) ApplyOrElse(x X, fallback func(X) Y) Y {
	return PartialFunctionApplyOrElseAs(p, x, func(v Y) Y { return v }, fallback)
}

// PartialFunctionApplyOrElseAs preserves Scala's widened result type without
// evaluating IsDefinedAt or the fallback on a successful selection.
func PartialFunctionApplyOrElseAs[X, Y, B any](p *PartialFunctionCombination[X,Y], x X, widen func(Y) B, fallback func(X) B) B {
	if value, ok := p.Unapply(x); ok {
		return widen(value)
	}
	return fallback(x)
}

func firstPartialFunctionResult[X, Y any](_ X, results []PartialFunctionMatch[Y]) (Y, bool) {
	if len(results) != 0 {
		return results[0].Value, true
	}
	var none Y
	return none, false
}

func Combine[X, Y any](funcs []PartialFunction[X,Y]) *PartialFunctionCombination[X,Y] {
	return NewSafeCombiner(funcs, firstPartialFunctionResult[X,Y]).Combination()
}

// CombineNoDup interpolates the argument only on the duplicate branch,
// just as in forceUniqueSelect.
func CombineNoDup[X, Y any](funcs []PartialFunction[X,Y]) *PartialFunctionCombination[X,Y] {
	selectResult := func(arg X, results []PartialFunctionMatch[Y]) (Y, bool) {
		switch len(results) {
		case 0:
			var none Y
			return none, false
		case 1:
			return results[0].Value, true
		default:
			gobrautil.Violation("Argument " + partialFunctionInterpolation(arg) + " is defined at more than one partial function.")
			panic("unreachable after Violation")
		}
	}
	return NewSafeCombiner(funcs, selectResult).Combination()
}

// errorMsg corresponds to Scala's result Nothing; its mapped callback must
// exit by throwing/panicking, not return.
func CombineWithErrorMsg[T, X, Y any](funcs []T, getFunc func(T) PartialFunction[X,Y], errorMsg func(X, []T)) *PartialFunctionCombination[X,Y] {
	entries := append([]T(nil), funcs...)
	partial := make([]PartialFunction[X,Y], len(entries))
	for i, t := range entries {
		partial[i] = getFunc(t)
	}
	selectResult := func(arg X, results []PartialFunctionMatch[Y]) (Y, bool) {
		switch len(results) {
		case 0:
			var none Y
			return none, false
		case 1:
			return results[0].Value, true
		default:
			matches := make([]T, len(results))
			for i, result := range results {
				matches[i] = entries[result.Index]
			}
			errorMsg(arg, matches)
			panic("unreachable after Nothing callback")
		}
	}
	return NewSafeCombiner(partial, selectResult).Combination()
}
