// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/GenericArithmeticSolver.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// GenericArithmeticSolver is the abstract solver. Type parameters: Typ = Type, E = Exp, V = Var (V <: E),
// P = Plus (P <: E), M = Minus (M <: E). Scala ClassTag context bounds on Plus and Minus are replaced by
// type parameter assertions any(x).(P) and any(x).(M).
//
// The abstract members are interface methods. The generic member Exp_deepCollect[A] is erased:
// A is replaced by any (call_form erased), callers cast with rt.As.
type GenericArithmeticSolver[Typ, E, V, P, M any] interface {
	Exp_type(exp E) Typ
	Exp_deepCollect(node E, f rt.PF[E, any]) []any
	Exp_contains(node E, other E) bool

	Type_isInt(typ Typ) bool

	Plus_apply(e1 E, e2 E) E
	Plus_unapply(plus P) rt.Tuple2[E, E]

	Minus_apply(e1 E, e2 E) E
	Minus_unapply(minus M) rt.Tuple2[E, E]
}

// SolverResult is the sealed trait of solver results.
type SolverResult[E, V any] interface {
	Is_SolverResult()
	ReadableMessage() string
}

// PreSolvingError is a solver result for an error detected before solving.
type PreSolvingError[E, V any] struct {
	msg string
}

func NewPreSolvingError[E, V any](msg string) *PreSolvingError[E, V] {
	return &PreSolvingError[E, V]{msg: msg}
}

func (*PreSolvingError[E, V]) Is_SolverResult()          {}
func (*PreSolvingError[E, V]) ProductPrefix() string     { return "PreSolvingError" }
func (r *PreSolvingError[E, V]) ProductElements() []any  { return []any{r.msg} }
func (p *PreSolvingError[E, V]) Msg() string             { return p.msg }
func (p *PreSolvingError[E, V]) ReadableMessage() string { return p.msg }

// SolvingFailure is a solver result for a failed solve.
type SolvingFailure[E, V any] struct {
	lhs E
	rhs E
	y   V
}

func NewSolvingFailure[E, V any](lhs E, rhs E, y V) *SolvingFailure[E, V] {
	return &SolvingFailure[E, V]{lhs: lhs, rhs: rhs, y: y}
}

func (*SolvingFailure[E, V]) Is_SolverResult()         {}
func (*SolvingFailure[E, V]) ProductPrefix() string    { return "SolvingFailure" }
func (r *SolvingFailure[E, V]) ProductElements() []any { return []any{r.lhs, r.rhs, r.y} }
func (s *SolvingFailure[E, V]) Lhs() E                 { return s.lhs }
func (s *SolvingFailure[E, V]) Rhs() E                 { return s.rhs }
func (s *SolvingFailure[E, V]) Y() V                   { return s.y }
func (s *SolvingFailure[E, V]) ReadableMessage() string {
	return fmt.Sprintf("Solving for %s failed at %s == %s", rt.Str(s.y), rt.Str(s.lhs), rt.Str(s.rhs))
}

// SolvingSuccess is a solver result for a successful solve.
type SolvingSuccess[E, V any] struct {
	y   V
	rhs E
}

func NewSolvingSuccess[E, V any](y V, rhs E) *SolvingSuccess[E, V] {
	return &SolvingSuccess[E, V]{y: y, rhs: rhs}
}

func (*SolvingSuccess[E, V]) Is_SolverResult()         {}
func (*SolvingSuccess[E, V]) ProductPrefix() string    { return "SolvingSuccess" }
func (r *SolvingSuccess[E, V]) ProductElements() []any { return []any{r.y, r.rhs} }
func (s *SolvingSuccess[E, V]) Y() V                   { return s.y }
func (s *SolvingSuccess[E, V]) Rhs() E                 { return s.rhs }
func (s *SolvingSuccess[E, V]) ReadableMessage() string {
	return fmt.Sprintf("Solving succeeded with %s == %s", rt.Str(s.y), rt.Str(s.rhs))
}

// GenericArithmeticSolver_Solve is the concrete solve member of GenericArithmeticSolver.
func GenericArithmeticSolver_Solve[Typ, E, V, P, M any](self GenericArithmeticSolver[Typ, E, V, P, M], lhs V, rhs E, y V) SolverResult[E, V] {
	if !self.Type_isInt(self.Exp_type(rt.As[E](lhs))) {
		return NewPreSolvingError[E, V](fmt.Sprintf("LHS must be an int, but found %s of type %s", rt.Str(lhs), rt.Str(self.Exp_type(rt.As[E](lhs)))))
	}
	if !self.Type_isInt(self.Exp_type(rhs)) {
		return NewPreSolvingError[E, V](fmt.Sprintf("RHS must be an int, but found %s of sort %s", rt.Str(rhs), rt.Str(self.Exp_type(rhs))))
	}

	rhsOccurrences := len(self.Exp_deepCollect(rhs, func(n E) (any, bool) {
		if rt.Equal(n, y) {
			return y, true
		}
		return nil, false
	}))

	if rt.Equal(lhs, y) {
		return NewPreSolvingError[E, V](fmt.Sprintf("The LHS must be different from %s", rt.Str(y)))
	} else if rhsOccurrences != 1 {
		return NewPreSolvingError[E, V](fmt.Sprintf("%s must occur exactly once in the RHS, but it occurs %d in %s", rt.Str(y), rhsOccurrences, rt.Str(rhs)))
	}
	return GenericArithmeticSolver_doSolve(self, rt.As[E](lhs), rhs, y)
}

// GenericArithmeticSolver_doSolve is the tail-recursive doSolve member (private in Scala).
func GenericArithmeticSolver_doSolve[Typ, E, V, P, M any](self GenericArithmeticSolver[Typ, E, V, P, M], lhs E, rhs E, y V) SolverResult[E, V] {
	for {
		if rt.Equal(rhs, y) {
			return NewSolvingSuccess[E, V](y, lhs)
		}
		if p, ok := any(rhs).(P); ok {
			pair := self.Plus_unapply(p)
			t1, t2 := pair.F1, pair.F2
			if self.Exp_contains(t1, rt.As[E](y)) {
				lhs, rhs = self.Minus_apply(lhs, t2), t1
			} else {
				lhs, rhs = self.Minus_apply(lhs, t1), t2
			}
			continue
		}
		if m, ok := any(rhs).(M); ok {
			pair := self.Minus_unapply(m)
			t1, t2 := pair.F1, pair.F2
			if self.Exp_contains(t1, rt.As[E](y)) {
				lhs, rhs = self.Plus_apply(lhs, t2), t1
			} else {
				lhs, rhs = self.Minus_apply(t1, lhs), t2
			}
			continue
		}
		return NewSolvingFailure[E, V](lhs, rhs, y)
	}
}

// PlusT is the object Plus of GenericArithmeticSolver: apply and unapply delegate to the abstract members.
type PlusT[Typ, E, V, P, M any] struct {
	self GenericArithmeticSolver[Typ, E, V, P, M]
}

// NewPlusT constructs the object Plus of the given solver.
func NewPlusT[Typ, E, V, P, M any](self GenericArithmeticSolver[Typ, E, V, P, M]) *PlusT[Typ, E, V, P, M] {
	return &PlusT[Typ, E, V, P, M]{self: self}
}

func (p *PlusT[Typ, E, V, P, M]) Apply(e1 E, e2 E) E { return p.self.Plus_apply(e1, e2) }
func (p *PlusT[Typ, E, V, P, M]) Unapply(plus P) rt.Option[rt.Tuple2[E, E]] {
	return rt.Some(p.self.Plus_unapply(plus))
}

// MinusObjT is the object Minus of GenericArithmeticSolver: apply and unapply delegate to the abstract members.
type MinusObjT[Typ, E, V, P, M any] struct {
	self GenericArithmeticSolver[Typ, E, V, P, M]
}

// MinusObj constructs the object Minus of the given solver.
func MinusObj[Typ, E, V, P, M any](self GenericArithmeticSolver[Typ, E, V, P, M]) *MinusObjT[Typ, E, V, P, M] {
	return &MinusObjT[Typ, E, V, P, M]{self: self}
}

func (m *MinusObjT[Typ, E, V, P, M]) Apply(e1 E, e2 E) E { return m.self.Minus_apply(e1, e2) }
func (m *MinusObjT[Typ, E, V, P, M]) Unapply(minus M) rt.Option[rt.Tuple2[E, E]] {
	return rt.Some(m.self.Minus_unapply(minus))
}
