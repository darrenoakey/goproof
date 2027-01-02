// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/supporters/functions/MaskHeapFunctionEncoding.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/** Function encoding of the maskHeap mode: heap-dependent functions take one heap
 * argument per resource in their precondition, definitional axioms are triggered
 * Carbon-style (the definition materializes at a predicate trigger's heap; frame
 * axioms bridge to the application's heap via footprint-snapshot equality), and
 * frame/precondition-frame/qp-frame axioms state that a function's value and its
 * precondition's truth depend only on the footprint snapshot. */
// MaskHeapFunctionEncoding is the class of the same name.
type MaskHeapFunctionEncoding struct {
	DefaultFunctionEncoding
	symbolConverter   SymbolConverter
	identifierFactory IdentifierFactory
	frameInfos        *rt.MutMap[*FunctionData, *FrameInfo]
	condFrameFunc     *Fun
}

// FrameInfo is the private class FrameInfo.
type FrameInfo struct {
	qpPrecondId int
	qpCondFuncs []rt.Tuple2[*Fun, *silver.Forall]
	funcFrame   Term
}

func NewFrameInfo() *FrameInfo                                          { return &FrameInfo{} }
func (f *FrameInfo) QpPrecondId() int                                   { return f.qpPrecondId }
func (f *FrameInfo) SetQpPrecondId(v int)                               { f.qpPrecondId = v }
func (f *FrameInfo) QpCondFuncs() []rt.Tuple2[*Fun, *silver.Forall]     { return f.qpCondFuncs }
func (f *FrameInfo) SetQpCondFuncs(v []rt.Tuple2[*Fun, *silver.Forall]) { f.qpCondFuncs = v }
func (f *FrameInfo) FuncFrame() Term                                    { return f.funcFrame }
func (f *FrameInfo) SetFuncFrame(v Term)                                { f.funcFrame = v }

func NewMaskHeapFunctionEncoding(symbolConverter SymbolConverter, identifierFactory IdentifierFactory) *MaskHeapFunctionEncoding {
	x := &MaskHeapFunctionEncoding{
		symbolConverter:   symbolConverter,
		identifierFactory: identifierFactory,
		frameInfos:        rt.NewMutMap[*FunctionData, *FrameInfo](),
	}
	x.InitSelf(x)
	x.condFrameFunc = FunObj.Apply2(IdentifierObj.Apply("internalCondFrame"), []Sort{Bool, Snap, Snap}, Snap)
	return x
}

// CondFrameFunc is the val condFrameFunc of the class.
func (x *MaskHeapFunctionEncoding) CondFrameFunc() *Fun { return x.condFrameFunc }

func (x *MaskHeapFunctionEncoding) resourcesOf(data *FunctionData) []any {
	return MaskHeapSupporter.GetResourceSeq(data.ProgramFunction().Pres(), data.Program())
}

func (x *MaskHeapFunctionEncoding) StateArgs(function *silver.Function, program *silver.Program, identifierFactory IdentifierFactory) []*Var {
	resources := MaskHeapSupporter.GetResourceSeq(function.Pres(), program)
	out := []*Var{}
	for _, r := range resources {
		var name string
		var sort_ Sort
		switch rr := r.(type) {
		case *silver.Field:
			name = rr.Name()
			sort_ = NewHeapSort(x.symbolConverter.ToSort(rr.Typ()))
		case *silver.Predicate:
			name = rr.Name()
			sort_ = PredHeapSort
		case *MagicWandIdentifier:
			name = rr.String()
			sort_ = WandHeapSort
		default:
			panic(rt.NewMatchError(r))
		}
		out = append(out, VarObj.Apply(rt.T3(identifierFactory.Fresh("heap_"+name), sort_, false)))
	}
	return out
}

func (x *MaskHeapFunctionEncoding) AdaptAxiom(t Term, data *FunctionData) Term {
	resources := x.resourcesOf(data)
	snapParts := FromSnapTree.Apply2(Predef.Qs(), len(resources))
	resHeaps := []Term{}
	for _, sr := range rt.Zip(snapParts, resources) {
		s, r := sr.F1, sr.F2
		var srt Sort
		switch rr := r.(type) {
		case *silver.Field:
			srt = NewHeapSort(x.symbolConverter.ToSort(rr.Typ()))
		case *MagicWandIdentifier:
			srt = WandHeapSort
		default:
			srt = PredHeapSort
		}
		resHeaps = append(resHeaps, SnapToHeapObj.Apply(rt.T3(s, r, srt)))
	}
	return Term_Replace2(t, resHeaps, rt.Up[Term](data.StateArgs()))
}

func (x *MaskHeapFunctionEncoding) PredicateTriggerStateArg(data *FunctionData, predAcc *silver.PredicateAccess, translator *HeapAccessReplacingExpressionTranslator) Term {
	predicate := data.Program().FindPredicate(predAcc.PredicateName())
	resources := x.resourcesOf(data)
	resIndex := rt.IndexOf(resources, any(predicate))
	return data.StateArgs()[resIndex]
}

func (x *MaskHeapFunctionEncoding) DefinitionalAxiom(data *FunctionData, body Term, predicateTriggers []*App) Term {
	predTriggers := []*Trigger{}
	for _, pt := range predicateTriggers {
		// Prefer a Carbon-style pattern that does not constrain the shape of the
		// application's heap: the definition materializes at the trigger's heap,
		// and the frame axiom bridges to the application's heap via snapshot
		// equality. Only usable if the pattern still covers all quantified vars.
		decoupled := TriggerObj.Apply([]Term{data.TriggerFunctionApplication(), pt})
		covered := rt.EmptySet[*Var]()
		for _, p := range decoupled.P() {
			covered = covered.PlusAll(p.FreeVariables().Iterator())
		}
		if rt.Forall(data.Arguments(), covered.Contains) {
			predTriggers = append(predTriggers, decoupled)
		} else {
			predTriggers = append(predTriggers, TriggerObj.Apply([]Term{data.LimitedFunctionApplication(), pt}))
		}
	}
	predAxiom := Forall.Apply10(data.Arguments(), body, predTriggers)
	directAxiom := Forall.Apply7(data.Arguments(), body, TriggerObj.Apply([]Term{data.FunctionApplication()}))
	if len(predTriggers) != 0 {
		return AndObj.Apply(predAxiom, directAxiom)
	}
	return directAxiom
}

func (x *MaskHeapFunctionEncoding) TranslateFunctionApp(fun Applicable, snap Term, args []Term, func_ *silver.Function, program *silver.Program) Term {
	var createApp func(Term) Term
	createApp = func(trm Term) Term {
		switch t := trm.(type) {
		case *HeapMapTerm:
			return AppObj.Apply2(fun, rt.Concat(t.Heaps().Values(), args))
		case *Ite:
			return IteObj.Apply(rt.T3(t.T0(), createApp(t.T1()), createApp(t.T2())))
		default:
			resources := MaskHeapSupporter.GetResourceSeq(func_.Pres(), program)
			snapParts := FromSnapTree.Apply2(trm, len(resources))
			resHeaps := []Term{}
			for _, sr := range rt.Zip(snapParts, resources) {
				s, r := sr.F1, sr.F2
				if hts, ok := s.(*HeapToSnap); ok {
					resHeaps = append(resHeaps, hts.Heap())
					continue
				}
				var srt Sort
				switch rr := r.(type) {
				case *silver.Field:
					srt = NewHeapSort(x.symbolConverter.ToSort(rr.Typ()))
				case *MagicWandIdentifier:
					srt = WandHeapSort
				default:
					srt = PredHeapSort
				}
				resHeaps = append(resHeaps, SnapToHeapObj.Apply(rt.T3(s, r, srt)))
			}
			return AppObj.Apply2(fun, rt.Concat(resHeaps, args))
		}
	}
	return createApp(snap)
}

/* Frame machinery */

func (x *MaskHeapFunctionEncoding) frameFunction(data *FunctionData) *Fun {
	return FunctionSupporter.FrameVersion(data.Function(), len(x.resourcesOf(data)))
}

func (x *MaskHeapFunctionEncoding) preconditionFrameFunction(data *FunctionData) *Fun {
	return FunctionSupporter.PreconditionFrameVersion(data.Function(), len(x.resourcesOf(data)))
}

func (x *MaskHeapFunctionEncoding) AuxiliaryFunctions(data *FunctionData) []*Fun {
	return []*Fun{x.frameFunction(data), x.preconditionFrameFunction(data)}
}

func (x *MaskHeapFunctionEncoding) AuxiliaryAxioms(data *FunctionData) []Term {
	/* Like the value of the function, the truth of its precondition only depends on the
	 * footprint snapshot (preconditions are self-framing). The precondition frame axiom
	 * transfers precondition facts assumed at a call site's heaps to any other heaps with
	 * equal footprint, in particular to the heap at which a predicate trigger materializes
	 * the definitional axiom. It is only worth its instantiation cost (it creates a
	 * footprint-snapshot term per %precondition term, which can feed matching loops in
	 * user-level quantifiers) for functions whose definitional axiom actually uses
	 * predicate triggers. */
	preFrame := []Term{}
	if !data.PredicateTriggers().IsEmpty() {
		preFrame = []Term{x.preconditionFrameAxiom(data)}
	}
	return rt.Concat([]Term{x.frameAxiom(data)}, preFrame, x.qpFrameAxioms(data))
}

func (x *MaskHeapFunctionEncoding) DeclsAfterWellDefinedness(data *FunctionData) []Decl {
	fi := x.frameInfo(data)
	out := []Decl{}
	for _, cf := range fi.qpCondFuncs {
		out = append(out, FunctionDeclObj.Apply(cf.F1))
	}
	return out
}

func (x *MaskHeapFunctionEncoding) GetFrameVersion(data *FunctionData, args []Term, heaps []Term) Term {
	return Term_Replace2(x.frameInfo(data).funcFrame, rt.Up[Term](rt.Concat(data.FormalArgs().Values(), data.StateArgs())), rt.Concat(args, heaps))
}

func (x *MaskHeapFunctionEncoding) frameInfo(data *FunctionData) *FrameInfo {
	if fi, ok := x.frameInfos.Lookup(data); ok {
		return fi
	}
	fi := NewFrameInfo()
	fi.funcFrame = x.computeFrame(data, fi, data.ProgramFunction().Pres(), data.ProgramFunction().Name())
	x.frameInfos.Put(data, fi)
	return fi
}

func (x *MaskHeapFunctionEncoding) frameAxiom(data *FunctionData) Term {
	frameFuncApp := AppObj.Apply2(x.frameFunction(data), rt.Prepend(x.frameInfo(data).funcFrame, rt.Up[Term](data.FormalArgs().Values())))
	body := BuiltinEqualsObj.Apply(rt.T2[Term, Term](data.LimitedFunctionApplication(), frameFuncApp))
	return Forall.Apply7(data.Arguments(), body, TriggerObj.Apply([]Term{data.LimitedFunctionApplication()}))
}

func (x *MaskHeapFunctionEncoding) preconditionFrameAxiom(data *FunctionData) Term {
	frameFuncApp := AppObj.Apply2(x.preconditionFrameFunction(data), rt.Prepend(x.frameInfo(data).funcFrame, rt.Up[Term](data.FormalArgs().Values())))
	body := BuiltinEqualsObj.Apply(rt.T2[Term, Term](data.PreconditionFunctionApplication(), frameFuncApp))
	return Forall.Apply7(data.Arguments(), body, TriggerObj.Apply([]Term{data.PreconditionFunctionApplication()}))
}

func (x *MaskHeapFunctionEncoding) computeFrame(data *FunctionData, fi *FrameInfo, conjuncts []silver.Exp, functionName string) Term {
	resources := x.resourcesOf(data)
	if len(conjuncts) == 0 {
		return UnitObj
	}
	if len(conjuncts) == 1 {
		return x.computeFrameHelper(data, fi, conjuncts[0], functionName, resources)
	}
	return x.combineFrames(x.computeFrameHelper(data, fi, conjuncts[0], functionName, resources),
		x.computeFrame(data, fi, conjuncts[1:], functionName))
}

func (x *MaskHeapFunctionEncoding) combineFrames(a Term, b Term) Term {
	if rt.Equal(a, UnitObj) {
		return b
	}
	if rt.Equal(b, UnitObj) {
		return a
	}
	return CombineObj.Apply(rt.T2(a, b))
}

func (x *MaskHeapFunctionEncoding) condFrame(cond Term, thenTerm Term, elsTerm Term) Term {
	if rt.Equal(cond, TrueObj) {
		return thenTerm
	}
	if rt.Equal(cond, FalseObj) {
		return elsTerm
	}
	if rt.Equal(thenTerm, elsTerm) {
		return thenTerm
	}
	return AppObj.Apply2(x.condFrameFunc, []Term{cond, thenTerm, elsTerm})
}

func (x *MaskHeapFunctionEncoding) computeFrameHelper(data *FunctionData, fi *FrameInfo, assertion silver.Exp, name string, resources []any) Term {
	translateExp := func(e silver.Exp) Term {
		return x.AdaptAxiom(data.ExpressionTranslator().TranslatePostcondition(data.Program(), []silver.Exp{e}, data)[0], data)
	}

	frameFragment := func(t Term) Term {
		return t.Convert(Snap)
	}

	switch a := assertion.(type) {
	case silver.AccessPredicate:
		var resAcc Term
		switch la := a.Loc().(type) {
		case *silver.FieldAccess:
			recTerm := translateExp(la.Rcv())
			heapIndex := rt.IndexOf(resources, any(la.Field()))
			heap := data.StateArgs()[heapIndex]
			resAcc = HeapLookupObj.Apply(rt.T2[Term](heap, recTerm)).Convert(Snap)
		case *silver.PredicateAccess:
			pred := data.Program().FindPredicate(la.PredicateName())
			heapIndex := rt.IndexOf(resources, any(pred))
			heap := data.StateArgs()[heapIndex]
			argTerms := rt.Map1(la.Args2(), translateExp)
			argTerm := ToSnapTree.Apply(argTerms)
			resAcc = HeapLookupObj.Apply(rt.T2[Term](heap, argTerm))
		case *silver.MagicWand:
			mwi := MagicWandIdentifierObj.Apply(la, data.Program())
			heapIndex := rt.IndexOf(resources, any(mwi))
			heap := data.StateArgs()[heapIndex]
			argExps := la.SubexpressionsToEvaluate(data.Program())
			argTerms := rt.Map1(argExps, translateExp)
			argTerm := ToSnapTree.Apply(argTerms)
			resAcc = HeapLookupObj.Apply(rt.T2[Term](heap, argTerm))
		default:
			panic(rt.NewMatchError(la))
		}
		permTerm := translateExp(rt.As[silver.Exp](a.Perm().Replace(silver.NewWildcardPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos))))
		return x.condFrame(GreaterObj.Apply(rt.T2[Term, Term](permTerm, NoPerm)), resAcc, UnitObj)

	case *silver.Forall:
		// works the same for fields and predicates
		if silver.QuantifiedPermissionAssertion.Unapply(a).IsDefined() {
			fi.qpPrecondId = fi.qpPrecondId + 1
			condName := IdentifierObj.Apply(fmt.Sprintf("%s#condqp%d", name, fi.qpPrecondId))
			condFunc := FunObj.Apply2(condName, rt.Map1(data.Arguments(), func(v *Var) Sort { return v.Sort() }), Snap)
			fi.qpCondFuncs = rt.Append(fi.qpCondFuncs, rt.T2(condFunc, a))
			return frameFragment(AppObj.Apply2(condFunc, rt.Up[Term](data.Arguments())))
		}

	case *silver.Implies:
		return frameFragment(x.condFrame(translateExp(a.Left()), x.computeFrameHelper(data, fi, a.Right(), name, resources), UnitObj))

	case *silver.And:
		return x.combineFrames(x.computeFrameHelper(data, fi, a.Left(), name, resources), x.computeFrameHelper(data, fi, a.Right(), name, resources))

	case *silver.CondExp:
		return frameFragment(x.condFrame(translateExp(a.Cond()), x.computeFrameHelper(data, fi, a.Thn(), name, resources), x.computeFrameHelper(data, fi, a.Els(), name, resources)))

	case *silver.Let:
		instantiated := silver.Expressions.InstantiateVariables[silver.Exp](a.Body(), []silver.AbstractLocalVar{a.Variable().LocalVar()}, []silver.Exp{a.Exp()})
		return x.computeFrameHelper(data, fi, instantiated, name, resources)
	}
	if assertion.IsPure() {
		return UnitObj
	}
	panic(rt.NewMatchError(assertion))
}

func (x *MaskHeapFunctionEncoding) qpFrameAxioms(data *FunctionData) []Term {
	fi := x.frameInfo(data)

	translateExp := func(e silver.Exp) Term {
		return x.AdaptAxiom(data.ExpressionTranslator().TranslatePostcondition(data.Program(), []silver.Exp{e}, data)[0], data)
	}

	resources := x.resourcesOf(data)

	result := []Term{}
	for _, fn := range fi.qpCondFuncs {
		heapVars := rt.Take(data.Arguments(), len(resources))
		heaps1 := rt.Map1(heapVars, func(v *Var) *Var {
			return VarObj.Apply(rt.T3(x.identifierFactory.Fresh(v.Id().Name()), v.Sort(), false))
		})
		heaps2 := rt.Map1(heapVars, func(v *Var) *Var {
			return VarObj.Apply(rt.T3(x.identifierFactory.Fresh(v.Id().Name()), v.Sort(), false))
		})
		restArgs := rt.Drop(data.Arguments(), len(resources))

		var condTerm, argTermOrig, heap Term
		m, ok := silver.QuantifiedPermissionAssertion.Unapply(fn.F2).Unpack()
		if !ok {
			panic(rt.NewMatchError(fn.F2))
		}
		cond := m.F2
		ap := m.F3
		la := ap.Loc()
		condTrans := translateExp(cond)
		permGreaterNone := GreaterObj.Apply(rt.T2[Term, Term](translateExp(rt.As[silver.Exp](ap.Perm().Replace(silver.NewWildcardPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)))), NoPerm))
		var argTerm Term
		var res any
		switch l := la.(type) {
		case *silver.FieldAccess:
			argTerm = translateExp(l.Rcv())
			res = l.Field()
		case *silver.PredicateAccess:
			pred := data.Program().FindPredicate(l.PredicateName())
			argTerms := rt.Map1(l.Args2(), translateExp)
			argTerm = ToSnapTree.Apply(argTerms)
			res = pred
		case *silver.MagicWand:
			mwi := MagicWandIdentifierObj.Apply(l, data.Program())
			argExps := l.SubexpressionsToEvaluate(data.Program())
			argTerms := rt.Map1(argExps, translateExp)
			argTerm = ToSnapTree.Apply(argTerms)
			res = mwi
		default:
			panic(rt.NewMatchError(l))
		}
		heapIndex := rt.IndexOf(resources, any(res))
		heap = data.StateArgs()[heapIndex]
		condTerm = AndObj.Apply(condTrans, permGreaterNone)
		argTermOrig = argTerm

		qvars := rt.Map1(fn.F2.Variables(), func(vd *silver.LocalVarDecl) *Var {
			return rt.As[*Var](translateExp(vd.LocalVar()))
		})
		qvarNames := rt.EmptySet[string]()
		for _, qv := range qvars {
			qvarNames = qvarNames.Plus(qv.Id().Name())
		}
		pre := func(t Term) (Term, bool) {
			v, ok := t.(*Var)
			if !ok {
				return nil, false
			}
			if sid, ok := v.Id().(*SuffixedIdentifier); ok && qvarNames.Contains(sid.Prefix().Name()) {
				return VarObj.Apply(rt.T3[Identifier](NewSimpleIdentifier(sid.Prefix().Name()), v.Sort(), false)), true
			}
			return v, true
		}
		argTerm = argTermOrig.Transform(pre, func(t Term) bool { _, ok := pre(t); return !ok }, rt.EmptyPF[Term, Term]())

		hvs := rt.Up[Term](heapVars)
		hv1 := rt.Up[Term](heaps1)
		hv2 := rt.Up[Term](heaps2)
		cond1 := Term_Replace2(condTerm, hvs, hv1)
		cond2 := Term_Replace2(condTerm, hvs, hv2)
		argTerm1 := Term_Replace2(argTerm, hvs, hv1)
		argTerm2 := Term_Replace2(argTerm, hvs, hv2)
		heap1 := Term_Replace2(heap, hvs, hv1)
		heap2 := Term_Replace2(heap, hvs, hv2)
		lookup1 := HeapLookupObj.Apply(rt.T2(heap1, argTerm1))
		lookup2 := HeapLookupObj.Apply(rt.T2(heap2, argTerm2))
		sameVals := Forall.Apply7(qvars,
			ImpliesObj.Apply(rt.T2(AndObj.Apply(cond1, cond2), EqualsObj.Apply(lookup1, lookup2))),
			TriggerObj.Apply([]Term{lookup1, lookup2}))
		rest := rt.Up[Term](restArgs)
		app1 := AppObj.Apply2(fn.F1, rt.Concat(hv1, rest))
		app2 := AppObj.Apply2(fn.F1, rt.Concat(hv2, rest))
		resAx := Forall.Apply7(rt.Concat(heaps1, heaps2, restArgs),
			ImpliesObj.Apply(rt.T2[Term](sameVals, BuiltinEqualsObj.Apply(rt.T2[Term, Term](app1, app2)))),
			TriggerObj.Apply([]Term{app1, app2}))
		result = append(result, resAx)
	}
	return result
}
