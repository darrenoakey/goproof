// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/Triggers.scala

package silicon

import (
	"fmt"
	"reflect"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Trigger: class Trigger private[terms] (val p: Seq[Term]) extends StructuralEqualityUnaryOp[Seq[Term]]
type Trigger struct {
    sourceTrigger *sourceTriggerOwner
	p []Term
}

func NewTrigger(p any) *Trigger {
	switch x := p.(type) {
	case []Term:
        for _,t:=range x{sourceTermNativeGuard(t)}
		return &Trigger{p: x}
	case Term:
        sourceTermNativeGuard(x)
		return &Trigger{p: []Term{x}}
	}
	panic(rt.NewMatchError(p))
}

func (x *Trigger) P() []Term { x.requireOrdinaryTrigger();return x.p }

// Op: UnaryOp.op = getClass.getSimpleName.stripSuffix("$") + ":"
func (x *Trigger) Op() string { x.requireOrdinaryTrigger();return "Trigger:" }

// String: override lazy val toString = s"{${p.mkString(",")}}"
func (x *Trigger) String() string {
    if x.sourceTrigger!=nil{s,k:=sourceTriggerString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Trigger String held"})};return s}
	parts := make([]string, 0, len(x.p))
	for _, t := range x.p {
		parts = append(parts, rt.Str(t))
	}
	return "{" + strings.Join(parts, ",") + "}"
}

// Equals: StructuralEqualityUnaryOp.equals
func (x *Trigger) Equals(other any) bool {
    x.requireOrdinaryTrigger();if y,k:=other.(*Trigger);k&&y!=nil{y.requireOrdinaryTrigger()}
	if rt.Same(x, other) {
		return true
	}
	if o, ok := other.(*Trigger); ok {
		return rt.Equal(x.p, o.p)
	}
	return false
}

// HashCode: StructuralEqualityUnaryOp.hashCode = p.hashCode
func (x *Trigger) HashCode() int32 { x.requireOrdinaryTrigger();return rt.Hash(x.p) }

// TriggerObjT: object Trigger extends (Seq[Term] => Trigger)
type TriggerObjT struct{ _ byte }

var TriggerObj = &TriggerObjT{}

// Apply: def apply(ts: Seq[Term]) = new Trigger(ts)
func (*TriggerObjT) Apply(ts []Term) *Trigger {
	return NewTrigger(ts)
}

// Apply2: def apply(t: Term) = new Trigger(t :: Nil)
func (*TriggerObjT) Apply2(t Term) *Trigger {
	return NewTrigger([]Term{t})
}

// Unapply: def unapply(trigger: Trigger) = Some(trigger.p)
func (*TriggerObjT) Unapply(trigger *Trigger) rt.Option[[]Term] {
    trigger.requireOrdinaryTrigger()
	return rt.Some(trigger.p)
}

// TriggerGenerator: class TriggerGenerator extends GenericTriggerGenerator[Term, Sort, Term, Var, Quantification]
//
// Attention: The trigger generator is *not* thread-safe, among other things because its
// filters for accepting/rejecting possible triggers can be changed
// (see, e.g. [[GenericTriggerGenerator.setCustomIsForbiddenInTrigger]]).
type TriggerGenerator struct {
    sourceGenerator *sourceTriggerGeneratorOwner
	silver.GenericTriggerGeneratorBase[Term, Sort, Term, *Var, *Quantification]
}

func NewTriggerGenerator() *TriggerGenerator {
	x := &TriggerGenerator{}
	x.InitSelf(x)
	x.InitGenericTriggerGenerator()
	return x
}

func (*TriggerGenerator) Is_TriggerGenerator() {}

func (g *TriggerGenerator) HasSubnode(root Term, child Term) bool { g.requireOrdinarySourceTriggerGenerator(); return root.HasSubterm(child) }
func (g *TriggerGenerator) Visit(root Term, f rt.PF[Term, any])   { g.requireOrdinarySourceTriggerGenerator(); root.Visit(f) }
func (g *TriggerGenerator) DeepCollect(root Term, f rt.PF[Term, any]) []any {
    g.requireOrdinarySourceTriggerGenerator()
	return rt.Map1(Term_DeepCollect(root, f), func(r any) any { return r })
}
func (g *TriggerGenerator) ReduceTree(root Term, f func(Term, []any) any) any {
    g.requireOrdinarySourceTriggerGenerator()
	return Term_ReduceTree(root, f)
}
func (g *TriggerGenerator) Transform(root Term, f rt.PF[Term, Term]) Term {
    g.requireOrdinarySourceTriggerGenerator()
	recursive := func(t Term) bool { _, ok := f(t); return !ok }
	return UtilsPkgObj.Transform(root, f, recursive, rt.EmptyPF[Term, Term]())
}
func (g *TriggerGenerator) Quantification_vars(q *Quantification) []*Var { g.requireOrdinarySourceTriggerGenerator(); return q.Vars() }
func (g *TriggerGenerator) Exp_typ(term Term) Sort                       { g.requireOrdinarySourceTriggerGenerator(); return term.Sort() }
func (g *TriggerGenerator) Var(id string, sort Sort) *Var {
    g.requireOrdinarySourceTriggerGenerator()
	return VarObj.Apply(rt.Tuple3[Identifier, Sort, bool]{F1: IdentifierObj.Apply(id), F2: sort, F3: false})
}

// GenerateFirstTriggerGroup: def generateFirstTriggerGroup(vs, toSearch): Option[(Seq[Trigger], Seq[Var])]
func (g *TriggerGenerator) GenerateFirstTriggerGroup(vs []*Var, toSearch []Term) rt.Option[rt.Tuple2[[]*Trigger, []*Var]] {
    g.requireOrdinarySourceTriggerGenerator()
	res := g.GenerateFirstTriggerSetGroup(vs, toSearch)
	return res.Map(func(t rt.Tuple2[[]*silver.TriggerSet[Term], []*Var]) rt.Tuple2[[]*Trigger, []*Var] {
		triggerSet, extraVars := t.F1, t.F2
		triggers := make([]*Trigger, 0, len(triggerSet))
		for _, set := range triggerSet {
			triggers = append(triggers, NewTrigger(set.Exps()))
		}
		return rt.Tuple2[[]*Trigger, []*Var]{F1: triggers, F2: extraVars}
	})
}

// AssembleQuantification: def assembleQuantification(quantifier, qvars, body, toSearch, qid, isGlobal, axiomRewriter): Quantification
func (g *TriggerGenerator) AssembleQuantification(quantifier Quantifier, qvars []*Var, body Term, toSearch []Term, qid string, isGlobal bool, axiomRewriter *AxiomRewriter) *Quantification {
    g.requireOrdinarySourceTriggerGenerator()
	g.SetCustomIsForbiddenInTrigger(g.AdvancedIsForbiddenInTrigger())

	var triggers []*Trigger
	var extraVars []*Var
	if r, ok := g.GenerateFirstTriggerGroup(qvars, toSearch).Unpack(); ok {
		triggers, extraVars = r.F1, r.F2
	} else {
		triggers, extraVars = nil, nil
	}

	g.SetCustomIsForbiddenInTrigger(rt.EmptyPF[Term, bool]())

	quantification := QuantificationObj.Apply5(quantifier, append(append([]*Var{}, qvars...), extraVars...), body, triggers, qid, isGlobal)
	finalQuantification := quantification
	if rw, ok := axiomRewriter.Rewrite2(quantification).Unpack(); ok {
		finalQuantification = rw
	}
	return finalQuantification
}

// AssembleQuantification2: def assembleQuantification(quantifier, qvars, body, triggers, qid, isGlobal, axiomRewriter): Quantification
func (g *TriggerGenerator) AssembleQuantification2(quantifier Quantifier, qvars []*Var, body Term, triggers []*Trigger, qid string, isGlobal bool, axiomRewriter *AxiomRewriter) *Quantification {
    g.requireOrdinarySourceTriggerGenerator()
	quantification := QuantificationObj.Apply5(quantifier, qvars, body, triggers, qid, isGlobal)
	finalQuantification := quantification
	if rw, ok := axiomRewriter.Rewrite2(quantification).Unpack(); ok {
		finalQuantification = rw
	}
	return finalQuantification
}

// IsPossibleTrigger: def isPossibleTrigger(e: Term): Boolean
//
// True iff the given node is a possible trigger.
func (g *TriggerGenerator) IsPossibleTrigger(e Term) bool {
    g.requireOrdinarySourceTriggerGenerator()
	f := rt.OrElse(g.CustomIsPossibleTrigger(), func(e Term) (bool, bool) {
		switch x := e.(type) {
		case *Var:
			return false, true
		case *App:
			_, isFunction := x.Applicable().(Function)
			return isFunction, true
		case *CustomEquals, *PermMin, SeqTerm, *SeqLength, *SeqAt, *SeqIn,
			SetTerm, *SetIn, *SetCardinality,
			MultisetTerm, *MultisetCardinality, *MultisetCount,
			*MapLookup, *MapCardinality, *MapDomain, *MapRange, *MapUpdate,
			*MWSFLookup, SnapshotTerm, *Domain, *Lookup, *PredicateLookup:
			return true, true
		}
		return false, true
	})
	r, _ := f(e)
	return r
}

// IsForbiddenInTrigger: def isForbiddenInTrigger(term: Term)
//
// True iff the given node is not allowed in triggers.
func (g *TriggerGenerator) IsForbiddenInTrigger(term Term) bool {
    g.requireOrdinarySourceTriggerGenerator()
	f := rt.OrElse(g.CustomIsForbiddenInTrigger(), func(term Term) (bool, bool) {
		switch term.(type) {
		case *Plus, *Minus, *Times, *Div, *Mod,
			*Not, *Or, *And, *Implies, *Iff, *Ite,
			*BuiltinEquals,
			*Less, *AtMost, *Greater, *AtLeast,
			*PermTimes, *IntPermTimes, *PermIntDiv, *PermPermDiv, *PermPlus, *PermMinus,
			*PermLess, *PermAtMost,
			*Distinct:
			return true, true
		}
		return false, true
	})
	r, _ := f(term)
	return r
}

// AdvancedIsForbiddenInTrigger: val advancedIsForbiddenInTrigger: PartialFunction[Term, Boolean] = { case _: Plus | _: Minus => false }
func (g *TriggerGenerator) AdvancedIsForbiddenInTrigger() rt.PF[Term, bool] {
    g.requireOrdinarySourceTriggerGenerator()
	return func(term Term) (bool, bool) {
		switch term.(type) {
		case *Plus, *Minus:
			return false, true
		}
		return false, false
	}
}

// WithArgs: protected def withArgs(term: Term, args: Seq[Term]): Term
func (g *TriggerGenerator) WithArgs(term Term, args []Term) Term {
    g.requireOrdinarySourceTriggerGenerator()
	subterms := term.Subterms()
	rt.Assert(len(subterms) == len(args), func() string {
		simpleName := reflect.TypeOf(term).Elem().Name()
		return fmt.Sprintf("Cannot create a new instance of %s with arguments %s: %s only requires %d subterms, but %d arguments were provided",
			simpleName, rt.Str(args), simpleName, len(subterms), len(args))
	})
	t := term
	for i, sub := range subterms {
		if i >= len(args) {
			break
		}
		arg := args[i]
		if !rt.Equal(sub, arg) {
			t = t.Replace(sub, arg)
		}
	}
	return t
}

// GetArgs: protected def getArgs(term: Term): Seq[Term] = term.subterms
func (g *TriggerGenerator) GetArgs(term Term) []Term { g.requireOrdinarySourceTriggerGenerator(); return term.Subterms() }

// AxiomRewriter: class AxiomRewriter(counter: Counter, triggerGenerator: GenericTriggerGenerator[Term, Sort, Term, Var, Quantification])
//
//	extends GenericAxiomRewriter[Sort, Term, Var, Quantification, Equals, And, Implies, Plus, Minus, Trigger]
type AxiomRewriter struct {
 sourceRewriter *sourceAxiomRewriterOwner
	silver.GenericAxiomRewriterBase[Sort, Term, *Var, *Quantification, Equals, *And, *Implies, *Plus, *Minus, *Trigger]
	counter          *Counter
	triggerGenerator silver.GenericTriggerGenerator[Term, Sort, Term, *Var, *Quantification]
}

func NewAxiomRewriter(counter *Counter, triggerGenerator silver.GenericTriggerGenerator[Term, Sort, Term, *Var, *Quantification]) *AxiomRewriter {
 if counter!=nil&&counter.sourceCounter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Counter native AxiomRewriter constructor held"})};if g,k:=triggerGenerator.(*TriggerGenerator);k&&g.sourceGenerator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected TriggerGenerator native AxiomRewriter constructor held"})}
	x := &AxiomRewriter{counter: counter, triggerGenerator: triggerGenerator}
	x.InitSelf(x)
	return x
}

func (r *AxiomRewriter) Counter() *Counter { r.requireOrdinarySourceAxiomRewriter(); return r.counter }
func (r *AxiomRewriter) TriggerGenerator() silver.GenericTriggerGenerator[Term, Sort, Term, *Var, *Quantification] { r.requireOrdinarySourceAxiomRewriter();
	return r.triggerGenerator
}

// Rewrite2: def rewrite(quantification: Quantification): Option[Quantification]
//
//	= rewrite(quantification, quantification.triggers.map(trigger => TriggerSet(trigger.p)))
func (r *AxiomRewriter) Rewrite2(quantification *Quantification) rt.Option[*Quantification] { r.requireOrdinarySourceAxiomRewriter();
	triggerSets := make([]*silver.TriggerSet[Term], 0, len(quantification.Triggers()))
	for _, trigger := range quantification.Triggers() {
		triggerSets = append(triggerSets, silver.NewTriggerSet(trigger.P()))
	}
	return r.Rewrite(quantification, triggerSets)
}

/*
 * Abstract members - type arguments
 */

func (r *AxiomRewriter) Exp_type(exp Term) Sort { r.requireOrdinarySourceAxiomRewriter(); return exp.Sort() }

func (r *AxiomRewriter) Exp_shallowCollect(node Term, f rt.PF[Term, any]) []any { r.requireOrdinarySourceAxiomRewriter();
	out := Term_ShallowCollect(node, f)
	res := make([]any, 0, len(out))
	for _, o := range out {
		res = append(res, o)
	}
	return res
}

func (r *AxiomRewriter) Exp_contains(node Term, other Term) bool { r.requireOrdinarySourceAxiomRewriter(); return node.Contains(other) }
func (r *AxiomRewriter) Exp_replace(node Term, original Term, replacement Term) Term { r.requireOrdinarySourceAxiomRewriter();
	return node.Replace(original, replacement)
}

func (r *AxiomRewriter) Eq(e1 Term, e2 Term) Term { r.requireOrdinarySourceAxiomRewriter(); return EqualsObj.Apply(e1, e2) }
func (r *AxiomRewriter) And(es []Term) Term       { r.requireOrdinarySourceAxiomRewriter(); return AndObj.Apply2(es) }
func (r *AxiomRewriter) Implies(e1 Term, e2 Term) Term { r.requireOrdinarySourceAxiomRewriter();
	return ImpliesObj.Apply(rt.Tuple2[Term, Term]{F1: e1, F2: e2})
}

func (r *AxiomRewriter) Var_id(v *Var) string { r.requireOrdinarySourceAxiomRewriter(); return v.Id().Name() }

func (r *AxiomRewriter) Quantification_triggers(q *Quantification) []*Trigger { r.requireOrdinarySourceAxiomRewriter(); return q.Triggers() }
func (r *AxiomRewriter) Quantification_vars(q *Quantification) []*Var         { r.requireOrdinarySourceAxiomRewriter(); return q.Vars() }
func (r *AxiomRewriter) Quantification_body(q *Quantification) Term           { r.requireOrdinarySourceAxiomRewriter(); return q.Body() }

func (r *AxiomRewriter) Quantification_copy(q *Quantification, vars []*Var, body Term, triggers []*Trigger) *Quantification { r.requireOrdinarySourceAxiomRewriter();
	return q.Copy(func(c *QuantificationFields) {
		c.vars = vars
		c.body = body
		c.triggers = triggers
	})
}

func (r *AxiomRewriter) Trigger_exps(t *Trigger) []Term { r.requireOrdinarySourceAxiomRewriter(); return t.P() }
func (r *AxiomRewriter) Trigger(exps []Term) *Trigger   { r.requireOrdinarySourceAxiomRewriter(); return NewTrigger(exps) }

/* True iff the given node is not allowed in triggers */
func (r *AxiomRewriter) IsForbiddenInTrigger(e Term) bool { r.requireOrdinarySourceAxiomRewriter();
	return r.triggerGenerator.IsForbiddenInTrigger(e)
}

/*
 * Abstract members - dependencies
 */

func (r *AxiomRewriter) Solver() silver.GenericArithmeticSolver[Sort, Term, *Var, *Plus, *Minus] { r.requireOrdinarySourceAxiomRewriter();
	return SimpleArithmeticSolver
}

// Fresh: protected def fresh(name: String, typ: Type): Var = Var(Identifier(s"$name@rw${counter.next()}"), typ, false)
func (r *AxiomRewriter) Fresh(name string, typ Sort) *Var { r.requireOrdinarySourceAxiomRewriter();
	return VarObj.Apply(rt.Tuple3[Identifier, Sort, bool]{
		F1: IdentifierObj.Apply(fmt.Sprintf("%s@rw%d", name, r.counter.Next())),
		F2: typ,
		F3: false,
	})
}

// Log: protected def log(message: String): Unit = { // logger.println(message) }
func (*AxiomRewriter) Log(message string) {}

// Log2: protected def log(key: String, item: Any): Unit = log(key, item :: Nil)
func (r *AxiomRewriter) Log2(key string, item any) { r.requireOrdinarySourceAxiomRewriter();
	r.Log3(key, []any{item})
}

// Log3: protected def log(key: String, items: Iterable[Any]): Unit = { ... commented out upstream ... }
func (*AxiomRewriter) Log3(key string, items []any) {}

// SimpleArithmeticSolverT: object SimpleArithmeticSolver extends GenericArithmeticSolver[Sort, Term, Var, Plus, Minus]
type SimpleArithmeticSolverT struct{ _ byte }

var SimpleArithmeticSolver = &SimpleArithmeticSolverT{}

/*
 * Abstract members - type arguments
 */

func (*SimpleArithmeticSolverT) Exp_type(exp Term) Sort { return exp.Sort() }

func (*SimpleArithmeticSolverT) Exp_deepCollect(node Term, f rt.PF[Term, any]) []any {
	res := Term_DeepCollect(node, f)
	out := make([]any, 0, len(res))
	for _, r := range res {
		out = append(out, r)
	}
	return out
}

func (*SimpleArithmeticSolverT) Exp_contains(node Term, other Term) bool { return node.Contains(other) }

func (*SimpleArithmeticSolverT) Type_isInt(typ Sort) bool { return rt.Equal(typ, Int) }

func (*SimpleArithmeticSolverT) Plus_apply(e1 Term, e2 Term) Term {
	return PlusObj.Apply(rt.Tuple2[Term, Term]{F1: e1, F2: e2})
}
func (*SimpleArithmeticSolverT) Plus_unapply(plus *Plus) rt.Tuple2[Term, Term] {
	return rt.Tuple2[Term, Term]{F1: plus.P0(), F2: plus.P1()}
}

func (*SimpleArithmeticSolverT) Minus_apply(e1 Term, e2 Term) Term {
	return MinusObj.Apply(rt.Tuple2[Term, Term]{F1: e1, F2: e2})
}
func (*SimpleArithmeticSolverT) Minus_unapply(minus *Minus) rt.Tuple2[Term, Term] {
	return rt.Tuple2[Term, Term]{F1: minus.P0(), F2: minus.P1()}
}
