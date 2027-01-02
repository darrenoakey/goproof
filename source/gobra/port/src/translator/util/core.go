// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/Core.scala.
//
// Dependencies bound to ported packages:
//   - gobra-direct/ast/ast_internal  (Scala viper.gobra.ast.{internal => in}; constructors New* replace Scala `copy(...)(info)`)
//
// Translation notes (behaviour preserved):
//   - Scala `case class Core[+R](gen)` is Go `Core[R]` with field Gen. Scala's `flatMap`/`map` methods
//     become the generic functions CoreFlatMap and CoreMap, because Go methods cannot take type parameters.
//   - Scala object `Core` has overloaded `core`, `coreArgs` and `deepCore`, `deepCoreArgs`. Go has no overloading,
//     so each overload gets a distinct name keyed by its parameter type (for example CoreAccess, CoreExpr).
//   - Scala `copy(...)(info)` calls the case-class constructor, which carries `require` checks. The Go
//     translation calls the corresponding New* constructor for the same reason.
//   - Scala covariance (Vector[LocalVar] <: Vector[Expr]) is made explicit by CoreExprW, which widens
//     *in.LocalVar to in.Expr (and to in.Location where Scala needs a Location).
//   - Scala ClosureSpec.paramValues is represented by the internal AST ParamValues accessor.
package util

import (
	in "gobra-direct/ast/ast_internal"
)

// Core is a state-threading computation that consumes local variables from its input.
// Scala: case class Core[+R](gen: Vector[in.LocalVar] => (R, Vector[in.LocalVar])).
type Core[R any] struct {
	Gen func(args []*in.LocalVar) (R, []*in.LocalVar)
}

// Run returns the result of the computation for args. Scala: def run(args).
func (c Core[R]) Run(args []*in.LocalVar) R {
	r, _ := c.Gen(args)
	return r
}

// CoreFlatMap is Scala Core.flatMap.
func CoreFlatMap[R, Q any](c Core[R], f func(R) Core[Q]) Core[Q] {
	return Core[Q]{Gen: func(v1 []*in.LocalVar) (Q, []*in.LocalVar) {
		r1, v2 := c.Gen(v1)
		return f(r1).Gen(v2)
	}}
}

// CoreMap is Scala Core.map.
func CoreMap[R, Q any](c Core[R], f func(R) Q) Core[Q] {
	return Core[Q]{Gen: func(v1 []*in.LocalVar) (Q, []*in.LocalVar) {
		r1, v2 := c.Gen(v1)
		return f(r1), v2
	}}
}

// CoreUnit is Scala Core.unit.
func CoreUnit[R any](x R) Core[R] {
	return Core[R]{Gen: func(args []*in.LocalVar) (R, []*in.LocalVar) { return x, args }}
}

// CoreVector is Scala Core.vector. Effects run left to right over the elements.
func CoreVector[R any](x []Core[R]) Core[[]R] {
	acc := CoreUnit(make([]R, 0))
	for i := len(x) - 1; i >= 0; i-- {
		l := x[i]
		r := acc
		acc = CoreFlatMap(l, func(v R) Core[[]R] {
			return CoreMap(r, func(xs []R) []R { return prependOne(v, xs) })
		})
	}
	return acc
}

// CoreOption is Scala Core.option. A nil pointer stands for None.
func CoreOption[R any](x *Core[R]) Core[*R] {
	if x == nil {
		return CoreUnit[*R](nil)
	}
	return CoreMap(*x, func(r R) *R { return &r })
}

// CoreExpr is Scala core(x: in.Expr): Core[in.LocalVar]. It consumes the next argument variable.
func CoreExpr(_ in.Expr) Core[*in.LocalVar] {
	return Core[*in.LocalVar]{Gen: func(args []*in.LocalVar) (*in.LocalVar, []*in.LocalVar) {
		return args[0], args[1:]
	}}
}

// CoreExprW is CoreExpr with the LocalVar widened to in.Expr (Scala covariance of Vector[LocalVar]).
func CoreExprW(x in.Expr) Core[in.Expr] {
	return CoreMap(CoreExpr(x), func(lv *in.LocalVar) in.Expr { return lv })
}

// CoreExprs is Scala vector(x map core) with the Expr covariance made explicit.
func CoreExprs(xs []in.Expr) Core[[]in.Expr] {
	cores := make([]Core[in.Expr], len(xs))
	for i, x := range xs {
		cores[i] = CoreExprW(x)
	}
	return CoreVector(cores)
}

// CoreDeferrable is Scala core(x: in.Deferrable): Core[in.Deferrable].
func CoreDeferrable(x in.Deferrable) Core[in.Deferrable] {
	switch x := x.(type) {
	case *in.FunctionCall:
		return CoreMap(CoreExprs(x.Args), func(args []in.Expr) in.Deferrable {
			return in.NewFunctionCall(x.Targets, x.Func, args, x.Info)
		})
	case *in.MethodCall:
		return CoreFlatMap(CoreExprW(x.Recv), func(recv in.Expr) Core[in.Deferrable] {
			return CoreMap(CoreExprs(x.Args), func(args []in.Expr) in.Deferrable {
				return in.NewMethodCall(x.Targets, recv, x.Meth, args, x.Info)
			})
		})
	case *in.ClosureCall:
		return CoreFlatMap(CoreExprW(x.Closure), func(closure in.Expr) Core[in.Deferrable] {
			return CoreFlatMap(CoreExprs(x.Args), func(args []in.Expr) Core[in.Deferrable] {
				return CoreMap(DeepCoreClosureSpec(x.Spec), func(spec *in.ClosureSpec) in.Deferrable {
					return in.NewClosureCall(x.Targets, closure, args, spec, x.Info)
				})
			})
		})
	case *in.Fold:
		return CoreMap(CoreAccess(x.Acc), func(acc *in.Access) in.Deferrable {
			return in.NewFold(acc, x.Info)
		})
	case *in.Unfold:
		return CoreMap(CoreAccess(x.Acc), func(acc *in.Access) in.Deferrable {
			return in.NewUnfold(acc, x.Info)
		})
	case *in.PredExprFold:
		return CoreFlatMap(DeepCorePredicateConstructor(x.Base), func(base *in.PredicateConstructor) Core[in.Deferrable] {
			return CoreMap(CoreExprs(x.Args), func(args []in.Expr) in.Deferrable {
				return in.NewPredExprFold(base, args, x.P, x.Info)
			})
		})
	case *in.PredExprUnfold:
		return CoreFlatMap(DeepCorePredicateConstructor(x.Base), func(base *in.PredicateConstructor) Core[in.Deferrable] {
			return CoreMap(CoreExprs(x.Args), func(args []in.Expr) in.Deferrable {
				return in.NewPredExprUnfold(base, args, x.P, x.Info)
			})
		})
	default:
		panic("core: unmatched in.Deferrable")
	}
}

// CoreAccess is Scala core(x: in.Access): Core[in.Access].
func CoreAccess(x *in.Access) Core[*in.Access] {
	return CoreFlatMap(CoreAccessible(x.E), func(e in.Accessible) Core[*in.Access] {
		return CoreMap(CoreExprW(x.P), func(p in.Expr) *in.Access {
			return in.NewAccess(e, p, x.Info)
		})
	})
}

// CoreAccessible is Scala core(x: in.Accessible): Core[in.Accessible].
func CoreAccessible(x in.Accessible) Core[in.Accessible] {
	switch x := x.(type) {
	case *in.AccessiblePredicate:
		return CoreMap(CorePredicateAccess(x.Op), func(op in.PredicateAccess) in.Accessible {
			return in.NewAccessiblePredicate(op)
		})
	case *in.AccessibleExprAccess:
		return CoreMap(CoreExprW(x.Op), func(op in.Expr) in.Accessible {
			return in.NewAccessibleExprAccess(op)
		})
	case *in.AccessibleAddress:
		// Scala: core(x.op) on a Location selects the Expr overload; the LocalVar result is a Location.
		return CoreMap(CoreExpr(x.Op), func(op *in.LocalVar) in.Accessible {
			return in.NewAccessibleAddress(op)
		})
	case *in.AccessiblePredExpr:
		return CoreMap(CorePredExprInstance(x.Op), func(op *in.PredExprInstance) in.Accessible {
			return in.NewAccessiblePredExpr(op)
		})
	default:
		panic("core: unmatched in.Accessible")
	}
}

// CorePredicateAccess is Scala core(x: in.PredicateAccess): Core[in.PredicateAccess].
func CorePredicateAccess(x in.PredicateAccess) Core[in.PredicateAccess] {
	switch x := x.(type) {
	case *in.FPredicateAccess:
		return CoreMap(CoreExprs(x.Args), func(args []in.Expr) in.PredicateAccess {
			return in.NewFPredicateAccess(x.Pred, args, x.Info)
		})
	case *in.MPredicateAccess:
		return CoreFlatMap(CoreExprW(x.Recv), func(recv in.Expr) Core[in.PredicateAccess] {
			return CoreMap(CoreExprs(x.Args), func(args []in.Expr) in.PredicateAccess {
				return in.NewMPredicateAccess(recv, x.Pred, args, x.Info)
			})
		})
	case *in.MemoryPredicateAccess:
		return CoreMap(CoreExprW(x.Arg), func(arg in.Expr) in.PredicateAccess {
			return in.NewMemoryPredicateAccess(arg, x.Info)
		})
	default:
		panic("core: unmatched in.PredicateAccess")
	}
}

// CorePredExprInstance is Scala core(x: in.PredExprInstance): Core[in.PredExprInstance].
func CorePredExprInstance(x *in.PredExprInstance) Core[*in.PredExprInstance] {
	return CoreFlatMap(CoreExprW(x.Base), func(base in.Expr) Core[*in.PredExprInstance] {
		return CoreMap(CoreExprs(x.Args), func(args []in.Expr) *in.PredExprInstance {
			return in.NewPredExprInstance(base, args, x.Info)
		})
	})
}

// DeepCorePredicateConstructor is Scala deepCore(x: in.PredicateConstructor).
func DeepCorePredicateConstructor(x *in.PredicateConstructor) Core[*in.PredicateConstructor] {
	cores := make([]Core[in.ExprOpt], len(x.Args))
	for i, y := range x.Args {
		cores[i] = coreExprOpt(y)
	}
	return CoreMap(CoreVector(cores), func(args []in.ExprOpt) *in.PredicateConstructor {
		return in.NewPredicateConstructor(x.Proxy, x.ProxyT, args, x.Info)
	})
}

// DeepCoreClosureSpec is Scala deepCore(x: in.ClosureSpec).
func DeepCoreClosureSpec(x *in.ClosureSpec) Core[*in.ClosureSpec] {
	pvs := x.ParamValues()
	cores := make([]Core[in.ExprOpt], len(pvs))
	for i, pv := range pvs {
		cores[i] = coreExprOpt(pv)
	}
	return CoreMap(CoreVector(cores), func(paramValues []in.ExprOpt) *in.ClosureSpec {
		bindings := make([]in.SourceClosureParamBinding,0,len(paramValues))
		for idx, pv := range paramValues {
			if pv.Defined {
				bindings = append(bindings,in.SourceClosureParamBinding{Index:in.SourceClosureParamIndex(idx+1),Value:pv.Value})
			}
		}
		return in.NewClosureSpec(x.Func, in.NewSourceClosureParamMap(bindings), x.Info)
	})
}

// coreExprOpt is Scala option(y.map(core)) for an optional expression.
func coreExprOpt(y in.ExprOpt) Core[in.ExprOpt] {
	if !y.Defined {
		return CoreUnit(in.ExprOpt{})
	}
	return CoreMap(CoreExprW(y.Value), func(e in.Expr) in.ExprOpt {
		return in.ExprOpt{Value: e, Defined: true}
	})
}

// CoreArgsDeferrable is Scala coreArgs(x: in.Deferrable): Vector[in.Expr].
func CoreArgsDeferrable(x in.Deferrable) []in.Expr {
	switch x := x.(type) {
	case *in.FunctionCall:
		return x.Args
	case *in.MethodCall:
		return prependOne(x.Recv, x.Args)
	case *in.ClosureCall:
		return appendFresh(prependOne(x.Closure, x.Args), DeepCoreArgsClosureSpec(x.Spec))
	case *in.Fold:
		return CoreArgsAccess(x.Acc)
	case *in.Unfold:
		return CoreArgsAccess(x.Acc)
	case *in.PredExprFold:
		return appendFresh(DeepCoreArgsPredicateConstructor(x.Base), x.Args)
	case *in.PredExprUnfold:
		return appendFresh(DeepCoreArgsPredicateConstructor(x.Base), x.Args)
	default:
		panic("coreArgs: unmatched in.Deferrable")
	}
}

// CoreArgsAccess is Scala coreArgs(x: in.Access).
func CoreArgsAccess(x *in.Access) []in.Expr {
	return appendFresh(CoreArgsAccessible(x.E), []in.Expr{x.P})
}

// CoreArgsAccessible is Scala coreArgs(x: in.Accessible).
func CoreArgsAccessible(x in.Accessible) []in.Expr {
	switch x := x.(type) {
	case *in.AccessiblePredicate:
		return CoreArgsPredicateAccess(x.Op)
	case *in.AccessibleExprAccess:
		return CoreArgsExpr(x.Op)
	case *in.AccessibleAddress:
		return CoreArgsExpr(x.Op)
	case *in.AccessiblePredExpr:
		return CoreArgsPredExprInstance(x.Op)
	default:
		panic("coreArgs: unmatched in.Accessible")
	}
}

// CoreArgsPredicateAccess is Scala coreArgs(x: in.PredicateAccess).
func CoreArgsPredicateAccess(x in.PredicateAccess) []in.Expr {
	switch x := x.(type) {
	case *in.FPredicateAccess:
		return x.Args
	case *in.MPredicateAccess:
		return prependOne(x.Recv, x.Args)
	case *in.MemoryPredicateAccess:
		return []in.Expr{x.Arg}
	default:
		panic("coreArgs: unmatched in.PredicateAccess")
	}
}

// CoreArgsPredExprInstance is Scala coreArgs(x: in.PredExprInstance) = base +: args.
func CoreArgsPredExprInstance(x *in.PredExprInstance) []in.Expr {
	return prependOne(x.Base, x.Args)
}

// CoreArgsExpr is Scala coreArgs(x: in.Expr) = Vector(x).
func CoreArgsExpr(x in.Expr) []in.Expr {
	return []in.Expr{x}
}

// DeepCoreArgsPredicateConstructor is Scala deepCoreArgs(x: in.PredicateConstructor) = args.flatten.
func DeepCoreArgsPredicateConstructor(x *in.PredicateConstructor) []in.Expr {
	res := []in.Expr{}
	for _, y := range x.Args {
		if y.Defined {
			res = append(res, y.Value)
		}
	}
	return res
}

// DeepCoreArgsClosureSpec is Scala deepCoreArgs(x: in.ClosureSpec) = paramValues.flatten.
func DeepCoreArgsClosureSpec(x *in.ClosureSpec) []in.Expr {
	res := []in.Expr{}
	for _, pv := range x.ParamValues() {
		if pv.Defined {
			res = append(res, pv.Value)
		}
	}
	return res
}

// prependOne is Scala x +: xs, returning a fresh slice.
func prependOne[T any](x T, xs []T) []T {
	res := make([]T, 0, len(xs)+1)
	res = append(res, x)
	return append(res, xs...)
}

// appendFresh is Scala a ++ b, returning a fresh slice so that the inputs are never aliased.
func appendFresh[T any](a, b []T) []T {
	res := make([]T, 0, len(a)+len(b))
	res = append(res, a...)
	return append(res, b...)
}
