// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Triggers.scala

package silver

import (
	"fmt"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

// TriggersT is the object Triggers: utility methods for triggers.
type TriggersT struct{ _ byte }

var Triggers = &TriggersT{}

type TriggerGeneration interface {
	GenericTriggerGenerator[Node, Type, Exp, *LocalVar, QuantifiedExp]
	Is_TriggerGeneration()
	Trigger_exps(t *Trigger) []Exp
	Trigger(exps []Exp) *Trigger
}

type TriggerGenerationBase struct {
	GenericTriggerGeneratorBase[Node, Type, Exp, *LocalVar, QuantifiedExp]
}

type TriggerGenerationImpl struct{ TriggerGenerationBase }

func NewTriggerGeneration() TriggerGeneration {
	x := &TriggerGenerationImpl{}
	x.InitSelf(x)
	x.InitGenericTriggerGenerator()
	return x
}

func (*TriggerGenerationBase) Is_TriggerGeneration() {}

func (*TriggerGenerationBase) HasSubnode(root Node, child Node) bool { return root.HasSubnode(child) }
func (*TriggerGenerationBase) Visit(root Node, f rt.PF[Node, any])   { Node_Visit(root, f) }
func (*TriggerGenerationBase) DeepCollect(root Node, f rt.PF[Node, any]) []any {
	return Node_DeepCollect(root, f)
}
func (*TriggerGenerationBase) ReduceTree(root Node, f func(Node, []any) any) any {
	return Node_ReduceTree(root, f)
}
func (*TriggerGenerationBase) Transform(root Node, f rt.PF[Node, Node]) Node {
	return root.Transform(f, Traverse.Innermost())
}
func (*TriggerGenerationBase) Quantification_vars(q QuantifiedExp) []*LocalVar {
	return rt.Map1(q.Variables(), func(v *LocalVarDecl) *LocalVar { return v.LocalVar() })
}
func (*TriggerGenerationBase) Exp_typ(exp Exp) Type          { return exp.Typ() }
func (*TriggerGenerationBase) Trigger_exps(t *Trigger) []Exp { return t.Exps() }

func (*TriggerGenerationBase) Trigger(exps []Exp) *Trigger {
	return NewTrigger(exps, NoPosition, NoInfo, NoTrafos)
}
func (*TriggerGenerationBase) Var(id string, typ Type) *LocalVar {
	return NewLocalVar(id, typ, NoPosition, NoInfo, NoTrafos)
}

/* True iff the given node is a possible trigger */
func (b *TriggerGenerationBase) IsPossibleTrigger(e Exp) bool {
	r, _ := rt.OrElse(b.this().CustomIsPossibleTrigger(), func(e Exp) (bool, bool) {
		switch ee := e.(type) {
		case PossibleTrigger:
			return true, true
		case ExtensionExp:
			return ee.ExtensionIsValidTrigger(), true
		case *Old:
			_, ok := ee.Exp().(PossibleTrigger)
			return ok, true
		case *LabelledOld:
			_, ok := ee.Exp().(PossibleTrigger)
			return ok, true
		}
		return false, true
	})(e)
	return r
}

// IsForbiddenInTrigger: Note: If Add and Sub were type arguments of GenericTriggerGenerator, the latter
// could implement isForbiddenInTrigger already
func (b *TriggerGenerationBase) IsForbiddenInTrigger(e Exp) bool {
	r, _ := rt.OrElse(b.this().CustomIsForbiddenInTrigger(), func(e Exp) (bool, bool) {
		return Expressions.IsForbiddenInTrigger(e), true
	})(e)
	return r
}

func (*TriggerGenerationBase) WithArgs(e Exp, args []Exp) Exp {
	switch x := e.(type) {
	case PossibleTrigger:
		return x.WithArgs(args)
	case *FieldAccess:
		return x.WithArgs(args)
	case *Old:
		if pt, ok := x.Exp().(PossibleTrigger); ok {
			return NewOld(pt.WithArgs(args), x.Pos(), x.Info(), x.ErrT())
		}
	case *LabelledOld:
		if pt, ok := x.Exp().(PossibleTrigger); ok {
			return NewLabelledOld(pt.WithArgs(args), x.OldLabel(), x.Pos(), x.Info(), x.ErrT())
		}
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected expression %s", rt.Str(e))))
}

func (*TriggerGenerationBase) GetArgs(e Exp) []Exp {
	switch x := e.(type) {
	case PossibleTrigger:
		return x.GetArgs()
	case *FieldAccess:
		return x.GetArgs()
	case *Old:
		if pt, ok := x.Exp().(PossibleTrigger); ok {
			return pt.GetArgs()
		}
	case *LabelledOld:
		if pt, ok := x.Exp().(PossibleTrigger); ok {
			return pt.GetArgs()
		}
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected expression %s", rt.Str(e))))
}

func (*TriggerGenerationBase) GetVarsInExp(e Exp) rt.Set[*LocalVar] {
	return Expressions.GetContainedVariablesExcludingLet(e)
}

func (b *TriggerGenerationBase) ModifyPossibleTriggers(relevantVars []*LocalVar) rt.PF[Node, func([][]rt.Tuple3[Exp, []*LocalVar, []*LocalVar]) []rt.Tuple3[Exp, []*LocalVar, []*LocalVar]] {
	type app = rt.Tuple3[Exp, []*LocalVar, []*LocalVar]
	return func(n Node) (func([][]app) []app, bool) {
		switch x := n.(type) {
		case *Old:
			return func(results [][]app) []app {
				return rt.Map1(rt.Flatten(results), func(t app) app {
					exp := t.F1
					return rt.T3[Exp](NewOld(exp, exp.Pos(), exp.Info(), exp.ErrT()), t.F2, t.F3)
				})
			}, true
		case *LabelledOld:
			l := x.OldLabel()
			return func(results [][]app) []app {
				return rt.Map1(rt.Flatten(results), func(t app) app {
					exp := t.F1
					return rt.T3[Exp](NewLabelledOld(exp, l, exp.Pos(), exp.Info(), exp.ErrT()), t.F2, t.F3)
				})
			}, true
		case *Let:
			v, e, body := x.Variable(), x.Exp(), x.Body()
			return func(results [][]app) []app {
				return rt.FlatMap(rt.Flatten(results), func(t app) []app {
					exp := t.F1
					varIsUsed := body.Contains(v.LocalVar())
					coveredVars := rt.Filter(t.F2, func(cv *LocalVar) bool { return !rt.Equal(cv, v.LocalVar()) })
					if varIsUsed {
						coveredVars = rt.Concat(coveredVars, rt.Filter(relevantVars, func(rv *LocalVar) bool { return e.Contains(rv) }))
					}
					if varIsUsed && b.this().IsForbiddenInTrigger(e) {
						return nil
					}
					return []app{rt.T3(rt.As[Exp](exp.Replace(v.LocalVar(), e)), coveredVars, t.F3)}
				})
			}, true
		}
		return nil, false
	}
}

func (*TriggerGenerationBase) AdditionalRelevantVariables(relevantVars []*LocalVar, varsToAvoid []*LocalVar) rt.PF[Node, []*LocalVar] {
	return func(n Node) ([]*LocalVar, bool) {
		if x, ok := n.(*Let); ok {
			v, e, body := x.Variable(), x.Exp(), x.Body()
			if body.Contains(v.LocalVar()) &&
				rt.Exists(relevantVars, func(v *LocalVar) bool { return e.Contains(v) }) &&
				rt.Forall(varsToAvoid, func(v *LocalVar) bool { return !e.Contains(v) }) {
				return []*LocalVar{v.LocalVar()}, true
			}
		}
		return nil, false
	}
}

// DefaultTriggerGenerationT: We offer two objects with different configurations.
// If several Viper instances are to be used concurrently, code *must not* call the setCustomIsForbiddenTrigger and
// setCustomIsPossibleTrigger methods on these objects.
type DefaultTriggerGenerationT struct{ TriggerGenerationBase }

var DefaultTriggerGeneration = newDefaultTriggerGeneration()

func newDefaultTriggerGeneration() *DefaultTriggerGenerationT {
	x := &DefaultTriggerGenerationT{}
	x.InitSelf(x)
	x.InitGenericTriggerGenerator()
	return x
}

type TriggerGenerationWithAddAndSubtractT struct{ TriggerGenerationBase }

var TriggerGenerationWithAddAndSubtract = newTriggerGenerationWithAddAndSubtract()

func newTriggerGenerationWithAddAndSubtract() *TriggerGenerationWithAddAndSubtractT {
	x := &TriggerGenerationWithAddAndSubtractT{}
	x.InitSelf(x)
	x.InitGenericTriggerGenerator()
	x.SetCustomIsForbiddenInTrigger(func(e Exp) (bool, bool) {
		switch e.(type) {
		case *Add, *Sub:
			return false, true
		}
		return false, false
	})
	return x
}

type AxiomRewriterT struct {
	GenericAxiomRewriterBase[Type, Exp, *LocalVar, QuantifiedExp, *EqCmp, *And, *Implies, *Add, *Sub, *Trigger]
	nextUniqueId atomic.Int32
}

var AxiomRewriter = newAxiomRewriter()

func newAxiomRewriter() *AxiomRewriterT {
	x := &AxiomRewriterT{}
	x.InitSelf(x)
	return x
}

/*
 * Abstract members - type arguments
 */

func (*AxiomRewriterT) Exp_type(exp Exp) Type { return exp.Typ() }

func (*AxiomRewriterT) Exp_shallowCollect(node Exp, f rt.PF[Exp, any]) []any {
	return Visitor.ShallowCollect([]Exp{node}, Expressions.SubExps, f)
}

func (*AxiomRewriterT) Exp_contains(node Exp, other Exp) bool { return node.Contains(other) }
func (*AxiomRewriterT) Exp_replace(node Exp, original Exp, replacement Exp) Exp {
	return rt.As[Exp](node.Replace(original, replacement))
}

func (*AxiomRewriterT) Eq(e1 Exp, e2 Exp) Exp { return NewEqCmp(e1, e2, NoPosition, NoInfo, NoTrafos) }
func (*AxiomRewriterT) And(es []Exp) Exp {
	return rt.FoldLeft(es, Exp(NewTrueLit(NoPosition, NoInfo, NoTrafos)), func(acc Exp, e Exp) Exp {
		return NewAnd(acc, e, NoPosition, NoInfo, NoTrafos)
	})
}
func (*AxiomRewriterT) Implies(e1 Exp, e2 Exp) Exp {
	return NewImplies(e1, e2, NoPosition, NoInfo, NoTrafos)
}

func (*AxiomRewriterT) Var_id(v *LocalVar) string { return v.Name() }

func (*AxiomRewriterT) Quantification_triggers(q *Forall) []*Trigger { return q.Triggers() }
func (*AxiomRewriterT) Quantification_vars(q QuantifiedExp) []*LocalVar {
	return rt.Map1(q.Variables(), func(v *LocalVarDecl) *LocalVar { return v.LocalVar() })
}
func (*AxiomRewriterT) Quantification_body(q QuantifiedExp) Exp { return q.Exp() }

func (*AxiomRewriterT) Quantification_copy(q QuantifiedExp, vars []*LocalVar, body Exp, triggers []*Trigger) QuantifiedExp {
	variables := func() []*LocalVarDecl {
		return rt.Map1(vars, func(v *LocalVar) *LocalVarDecl {
			return NewLocalVarDecl(v.Name(), v.Typ(), v.Pos(), v.Info(), v.ErrT())
		})
	}
	switch q.(type) {
	case *Forall:
		return NewForall(variables(), triggers, body, q.Pos(), q.Info(), q.ErrT())
	case *Exists:
		return NewExists(variables(), triggers, body, q.Pos(), q.Info(), q.ErrT())
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected expression %s", rt.Str(q))))
}

func (*AxiomRewriterT) Trigger_exps(t *Trigger) []Exp { return t.Exps() }
func (*AxiomRewriterT) Trigger(exps []Exp) *Trigger {
	return NewTrigger(exps, NoPosition, NoInfo, NoTrafos)
}

/* True iff the given node is not allowed in triggers */
func (*AxiomRewriterT) IsForbiddenInTrigger(e Exp) bool {
	return DefaultTriggerGeneration.IsForbiddenInTrigger(e)
}

/*
 * Abstract members - dependencies
 */

func (*AxiomRewriterT) Solver() GenericArithmeticSolver[Type, Exp, *LocalVar, *Add, *Sub] {
	return SimpleArithmeticSolver
}

func (x *AxiomRewriterT) Fresh(name string, typ Type) *LocalVar {
	return NewLocalVar(fmt.Sprintf("__rw_%s%d", name, x.nextUniqueId.Add(1)), typ, NoPosition, NoInfo, NoTrafos)
}

func (*AxiomRewriterT) Log(message string)           {}
func (*AxiomRewriterT) Log2(key string, item any)    {}
func (*AxiomRewriterT) Log3(key string, items []any) {}

type SimpleArithmeticSolverT struct{ _ byte }

var SimpleArithmeticSolver = &SimpleArithmeticSolverT{}

/*
 * Abstract members - type arguments
 */

func (*SimpleArithmeticSolverT) Exp_type(exp Exp) Type { return exp.Typ() }

func (*SimpleArithmeticSolverT) Exp_deepCollect(node Exp, f rt.PF[Exp, any]) []any {
	return Visitor.DeepCollect([]Exp{node}, Expressions.SubExps, f)
}

func (*SimpleArithmeticSolverT) Exp_contains(node Exp, other Exp) bool { return node.Contains(other) }

func (*SimpleArithmeticSolverT) Type_isInt(typ Type) bool { return rt.Equal(typ, Int) }

func (*SimpleArithmeticSolverT) Plus_apply(e1 Exp, e2 Exp) Exp {
	return NewAdd(e1, e2, NoPosition, NoInfo, NoTrafos)
}
func (*SimpleArithmeticSolverT) Plus_unapply(add *Add) rt.Tuple2[Exp, Exp] {
	return rt.T2(add.Left(), add.Right())
}

func (*SimpleArithmeticSolverT) Minus_apply(e1 Exp, e2 Exp) Exp {
	return NewSub(e1, e2, NoPosition, NoInfo, NoTrafos)
}
func (*SimpleArithmeticSolverT) Minus_unapply(sub *Sub) rt.Tuple2[Exp, Exp] {
	return rt.T2(sub.Left(), sub.Right())
}
