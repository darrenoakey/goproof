// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/TermToZ3APIConverter.scala

package silicon

import (
	"fmt"
	"math/big"

	"gobra-direct/viper/deps/z3"
	"gobra-direct/viper/rt"
)

// TermToZ3APIConverter is the class viper.silicon.decider.TermToZ3APIConverter.
// It implements TermConverter[z3.Expr, z3.Sort, Unit] and silver.StatefulComponent.
type TermToZ3APIConverter struct {
	sanitizedNamesCache *rt.MutMap[string, string]
	nameSanitizer       *SmtlibNameSanitizer
	smtlibConverter     *TermToSMTLib2Converter

	ctx *z3.Context

	macros           *rt.MutMap[string, rt.Tuple2[[]*Var, Term]]
	sortCache        *rt.MutMap[Sort, z3.Sort]
	funcDeclCache    *rt.MutMap[rt.Tuple3[string, []Sort, Sort], *z3.FuncDecl]
	smtFuncDeclCache *rt.MutMap[rt.Tuple2[string, []Sort], rt.Tuple2[*z3.FuncDecl, []z3.Expr]]
	termCache        *rt.MutMap[Term, z3.Expr]

	snapSort           *z3.DatatypeSort
	unitConstructor    *z3.FuncDecl
	combineConstructor *z3.FuncDecl
	firstFunc          *z3.FuncDecl
	secondFunc         *z3.FuncDecl
}

func (*TermToZ3APIConverter) Is_TermConverter() {}

func NewTermToZ3APIConverter() *TermToZ3APIConverter {
	x := &TermToZ3APIConverter{}
	x.nameSanitizer = NewSmtlibNameSanitizer()
	x.smtlibConverter = NewTermToSMTLib2Converter()
	x.macros = rt.NewMutMap[string, rt.Tuple2[[]*Var, Term]]()
	x.sortCache = rt.NewMutMap[Sort, z3.Sort]()
	x.funcDeclCache = rt.NewMutMap[rt.Tuple3[string, []Sort, Sort], *z3.FuncDecl]()
	x.smtFuncDeclCache = rt.NewMutMap[rt.Tuple2[string, []Sort], rt.Tuple2[*z3.FuncDecl, []z3.Expr]]()
	x.termCache = rt.NewMutMap[Term, z3.Expr]()
	return x
}

func (x *TermToZ3APIConverter) Ctx() *z3.Context     { return x.ctx }
func (x *TermToZ3APIConverter) SetCtx(v *z3.Context) { x.ctx = v }

func (x *TermToZ3APIConverter) Macros() *rt.MutMap[string, rt.Tuple2[[]*Var, Term]] {
	return x.macros
}
func (x *TermToZ3APIConverter) SortCache() *rt.MutMap[Sort, z3.Sort] { return x.sortCache }
func (x *TermToZ3APIConverter) FuncDeclCache() *rt.MutMap[rt.Tuple3[string, []Sort, Sort], *z3.FuncDecl] {
	return x.funcDeclCache
}
func (x *TermToZ3APIConverter) SmtFuncDeclCache() *rt.MutMap[rt.Tuple2[string, []Sort], rt.Tuple2[*z3.FuncDecl, []z3.Expr]] {
	return x.smtFuncDeclCache
}
func (x *TermToZ3APIConverter) TermCache() *rt.MutMap[Term, z3.Expr] { return x.termCache }

// Convert2 is `def convert(s: Sort): Z3Sort`.
func (x *TermToZ3APIConverter) Convert2(s Sort) z3.Sort { return x.ConvertSort(s) }

// ConvertId is `def convertId(id: Identifier, sanitizeIdentifier: Boolean = true): String`.
func (x *TermToZ3APIConverter) ConvertId(id Identifier, sanitizeIdentifier bool) string {
	return x.smtlibConverter.Render6(id, sanitizeIdentifier)
}

func (x *TermToZ3APIConverter) GetSnapSort() *z3.DatatypeSort {
	if x.snapSort == nil {
		/*
			(declare-datatypes (($Snap 0)) ((
			($Snap.unit)
			($Snap.combine ($Snap.first $Snap) ($Snap.second $Snap)))))
		*/
		unit := x.ctx.MkConstructor("$Snap.unit", "is_$Snap.unit", nil, nil, nil)

		sortArray := []z3.Sort{nil, nil}
		combine := x.ctx.MkConstructor("$Snap.combine", "is_$Snap.combine",
			[]string{"$Snap.first", "$Snap.second"}, sortArray, []int{0, 0})
		x.snapSort = x.ctx.MkDatatypeSort("$Snap", []*z3.Constructor{unit, combine})
		x.unitConstructor = unit.ConstructorDecl()
		x.combineConstructor = combine.ConstructorDecl()
		accessors := combine.GetAccessorDecls()
		x.firstFunc = TermToZ3APIConverterObj.AsFuncDecl(accessors[0])
		x.secondFunc = TermToZ3APIConverterObj.AsFuncDecl(accessors[1])
	}
	return x.snapSort
}

func (x *TermToZ3APIConverter) GetUnitConstructor() *z3.FuncDecl {
	if x.unitConstructor == nil {
		x.GetSnapSort()
	}
	return x.unitConstructor
}

func (x *TermToZ3APIConverter) GetCombineConstructor() *z3.FuncDecl {
	if x.combineConstructor == nil {
		x.GetSnapSort()
	}
	return x.combineConstructor
}

func (x *TermToZ3APIConverter) GetFirstFunc() *z3.FuncDecl {
	if x.firstFunc == nil {
		x.GetSnapSort()
	}
	return x.firstFunc
}

func (x *TermToZ3APIConverter) GetSecondFunc() *z3.FuncDecl {
	if x.secondFunc == nil {
		x.GetSnapSort()
	}
	return x.secondFunc
}

func (x *TermToZ3APIConverter) SnapSort() *z3.DatatypeSort           { return x.snapSort }
func (x *TermToZ3APIConverter) SetSnapSort(v *z3.DatatypeSort)       { x.snapSort = v }
func (x *TermToZ3APIConverter) UnitConstructor() *z3.FuncDecl        { return x.unitConstructor }
func (x *TermToZ3APIConverter) SetUnitConstructor(v *z3.FuncDecl)    { x.unitConstructor = v }
func (x *TermToZ3APIConverter) CombineConstructor() *z3.FuncDecl     { return x.combineConstructor }
func (x *TermToZ3APIConverter) SetCombineConstructor(v *z3.FuncDecl) { x.combineConstructor = v }
func (x *TermToZ3APIConverter) FirstFunc() *z3.FuncDecl              { return x.firstFunc }
func (x *TermToZ3APIConverter) SetFirstFunc(v *z3.FuncDecl)          { x.firstFunc = v }
func (x *TermToZ3APIConverter) SecondFunc() *z3.FuncDecl             { return x.secondFunc }
func (x *TermToZ3APIConverter) SetSecondFunc(v *z3.FuncDecl)         { x.secondFunc = v }

func (x *TermToZ3APIConverter) ConvertSort(s Sort) z3.Sort {
	if e, ok := x.sortCache.Lookup(s); ok {
		return e
	}
	var res z3.Sort
	switch v := s.(type) {
	case *IntT:
		res = x.ctx.MkIntSort()
	case *BoolT:
		res = x.ctx.MkBoolSort()
	case *PermT:
		res = x.ctx.MkRealSort()
	case *SnapT:
		res = x.GetSnapSort()
	case *RefT:
		res = x.ctx.MkUninterpretedSort("$Ref")
	case *Map:
		res = x.ctx.MkUninterpretedSort("Map<" + x.ConvertSortName(v.KeySort()) + "~_" + x.ConvertSortName(v.ValueSort()) + ">")
	case *Seq:
		res = x.ctx.MkUninterpretedSort("Seq<" + x.ConvertSortName(v.ElementsSort()) + ">")
	case *Set:
		res = x.ctx.MkUninterpretedSort("Set<" + x.ConvertSortName(v.ElementsSort()) + ">")
	case *Multiset:
		res = x.ctx.MkUninterpretedSort("Multiset<" + x.ConvertSortName(v.ElementsSort()) + ">")
	case *UserSort:
		res = x.ctx.MkUninterpretedSort(x.ConvertId(v.Id(), true))
	case *SMTSort:
		// workaround: since we cannot create a built-in sort from its name, we let Z3 parse
		// a string that uses the sort, take the AST, and get the func decl from there, so that we can
		// programmatically create a func app.
		workaround := x.ctx.ParseSMTLIB2String("(declare-const workaround "+rt.Str(v.Id())+") (assert (= workaround workaround))", nil, nil, nil, nil)
		res = workaround[0].GetArgs()[0].GetSort()
	case *FieldValueFunction:
		res = x.ctx.MkUninterpretedSort("$FVF<" + v.FieldName() + ">")
	case *PredicateSnapFunction:
		res = x.ctx.MkUninterpretedSort("$PSF<" + v.PredName() + ">")
	case *FieldPermFunction:
		res = x.ctx.MkUninterpretedSort("$FPM") // text("$FPM")
	case *PredicatePermFunction:
		res = x.ctx.MkUninterpretedSort("$PPM") // text("$PPM")
	case *MagicWandSnapFunctionT:
		res = x.ctx.MkUninterpretedSort("$MWSF")
	case *UnitT:
		/* Should never occur */
		panic(rt.NewNotImplementedError("an implementation is missing"))
	default:
		panic(rt.NewMatchError(s))
	}
	x.sortCache.Put(s, res)
	return res
}

func (x *TermToZ3APIConverter) ConvertSortSymbol(s Sort) rt.Option[z3.Symbol] {
	switch v := s.(type) {
	case *IntT:
		return rt.None[z3.Symbol]()
	case *BoolT:
		return rt.None[z3.Symbol]()
	case *PermT:
		return rt.None[z3.Symbol]()
	case *SnapT:
		return rt.Some(x.ctx.MkSymbol("$Snap"))
	case *RefT:
		return rt.Some(x.ctx.MkSymbol("$Ref"))
	case *Map:
		return rt.Some(x.ctx.MkSymbol("Map<" + x.ConvertSortName(v.KeySort()) + "~_" + x.ConvertSortName(v.ValueSort()) + ">"))
	case *Seq:
		return rt.Some(x.ctx.MkSymbol("Seq<" + x.ConvertSortName(v.ElementsSort()) + ">"))
	case *Set:
		return rt.Some(x.ctx.MkSymbol("Set<" + x.ConvertSortName(v.ElementsSort()) + ">"))
	case *Multiset:
		return rt.Some(x.ctx.MkSymbol("Multiset<" + x.ConvertSortName(v.ElementsSort()) + ">"))
	case *UserSort:
		return rt.Some(x.ctx.MkSymbol(x.ConvertId(v.Id(), true)))
	case *SMTSort:
		/* Should never occur */
		panic(rt.NewNotImplementedError("an implementation is missing"))
	case *UnitT:
		/* Should never occur */
		panic(rt.NewNotImplementedError("an implementation is missing"))
	case *FieldValueFunction:
		return rt.Some(x.ctx.MkSymbol("$FVF<" + v.FieldName() + ">"))
	case *PredicateSnapFunction:
		return rt.Some(x.ctx.MkSymbol("$PSF<" + v.PredName() + ">"))
	case *FieldPermFunction:
		return rt.Some(x.ctx.MkSymbol("$FPM")) // text("$FPM")
	case *PredicatePermFunction:
		return rt.Some(x.ctx.MkSymbol("$PPM")) // text("$PPM")
	case *MagicWandSnapFunctionT:
		return rt.Some(x.ctx.MkSymbol("$MWSF"))
	default:
		panic(rt.NewMatchError(s))
	}
}

func (x *TermToZ3APIConverter) ConvertSortName(sort Sort) string {
	return x.smtlibConverter.ConvertSanitized(sort)
}

func (x *TermToZ3APIConverter) Convert4(fd *FunctionDecl) *z3.FuncDecl {
	id := x.ConvertId(fd.Func().Id(), true)
	argSorts := []z3.Sort{}
	for _, s := range fd.Func().ArgSorts() {
		if _, isUnit := s.(*UnitT); !isUnit {
			argSorts = append(argSorts, x.ConvertSort(s))
		}
	}
	return x.ctx.MkFuncDecl(id, argSorts, x.ConvertSort(fd.Func().ResultSort()))
}

func (x *TermToZ3APIConverter) ConvertFuncSymbol(fd *FunctionDecl) z3.Symbol {
	return x.ctx.MkSymbol(x.ConvertId(fd.Func().Id(), true))
}

func (x *TermToZ3APIConverter) Convert5(md *MacroDecl) rt.Tuple2[*z3.FuncDecl, z3.BoolExpr] {
	convertArgs := func() []z3.Expr { return rt.Map1(md.Args(), func(a *Var) z3.Expr { return x.Convert(a) }) }
	func_ := x.ctx.MkFuncDecl(x.ConvertId(md.Id(), true), rt.Map1(md.Args(), func(a *Var) z3.Sort { return x.ConvertSort(a.Sort()) }), x.ConvertSort(md.Body().Sort()))
	app := x.ctx.MkApp(func_, convertArgs()...)
	patterns := []*z3.Pattern{x.ctx.MkPattern(app)}
	quant := x.ctx.MkForall(convertArgs(), x.ctx.MkEq(x.ConvertTerm(md.Body()), app), 1, patterns, nil, x.ctx.MkSymbol(md.Id().Name()), nil)
	return rt.T2[*z3.FuncDecl, z3.BoolExpr](func_, quant)
}

func (x *TermToZ3APIConverter) Convert6(swd *SortWrapperDecl) *z3.FuncDecl {
	id := swd.Id()
	fct := FunctionDeclObj.Apply(FunObj.Apply3(id, swd.From(), swd.To()))
	return x.Convert4(fct)
}

func (x *TermToZ3APIConverter) ConvertSortWrapperSymbol(swd *SortWrapperDecl) z3.Symbol {
	id := swd.Id()
	fct := FunctionDeclObj.Apply(FunObj.Apply3(id, swd.From(), swd.To()))
	return x.ConvertFuncSymbol(fct)
}

func (x *TermToZ3APIConverter) Convert3(d Decl) struct{} {
	// not used
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (x *TermToZ3APIConverter) Convert(t Term) z3.Expr {
	return x.ConvertTerm(t)
}
func (x *TermToZ3APIConverter) ConvertTerm(term Term) z3.Expr {
	if cached, ok := x.termCache.Lookup(term); ok {
		return cached
	}
	var res z3.Expr
	switch t := term.(type) {
	case Literal:
		switch l := t.(type) {
		case *IntLiteral:
			if l.N().Sign() >= 0 {
				res = x.ctx.MkInt(l.N().String())
			} else {
				n := new(big.Int).Neg(l.N())
				res = x.ctx.MkUnaryMinus(x.ctx.MkInt(n.String()))
			}
		case *TrueObjT:
			res = x.ctx.MkTrue()
		case *FalseObjT:
			res = x.ctx.MkFalse()
		case *NullObjT:
			res = x.ctx.MkConst("$Ref.null", x.ctx.MkUninterpretedSort("$Ref"))
		case *UnitObjT:
			res = x.ctx.MkConst2(x.GetUnitConstructor())
		case *SeqNil:
			res = x.CreateApp("Seq_empty", []Term{}, l.Sort())
		case *EmptySet:
			res = x.CreateApp("Set_empty", []Term{}, l.Sort())
		case *EmptyMultiset:
			res = x.CreateApp("Multiset_empty", []Term{}, l.Sort())
		case *EmptyMap:
			res = x.CreateApp("Map_empty", []Term{}, l.Sort())
		default:
			panic(rt.NewMatchError(l))
		}

	case *Ite:
		res = x.ctx.MkITE(TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t.T0())), TermToZ3APIConverterObj.AsAny(x.ConvertTerm(t.T1())), TermToZ3APIConverterObj.AsAny(x.ConvertTerm(t.T2())))

	case *Var:
		res = x.ctx.MkConst(x.ConvertId(t.Id(), true), x.ConvertSort(t.Sort()))

	case Application[Applicable]:
		app := t
		switch app.Applicable().(type) {
		case *SMTFun:
			res = x.CreateSMTApp(x.ConvertId(app.Applicable().Id(), false), app.Args())
		default:
			if varsBody, ok := x.macros.Lookup(app.Applicable().Id().Name()); ok {
				vars := varsBody.F1
				body := varsBody.F2
				if len(vars) != len(app.Args()) {
					panic(rt.NewRuntimeException("macro usage doesn't match"))
				}
				substituted := Term_Replace2(body, rt.Up[Term](vars), app.Args())
				res = x.Convert(substituted)
			} else {
				res = x.CreateApp(x.ConvertId(app.Applicable().Id(), true), app.Args(), app.Sort())
			}
		}

	/* Handle quantifiers that have at most one trigger set */
	case *Quantification:
		quant := t.Q()
		vars := t.Vars()
		body := t.Body()
		triggers := t.Triggers()
		name := t.Name()
		weight := t.Weight()
		if len(vars) == 0 {
			res = x.ConvertTerm(body)
		} else {
			qvarExprs := rt.Map1(vars, func(v *Var) z3.Expr { return x.Convert(v) })
			nonEmptyTriggers := []*Trigger{}
			for _, trig := range triggers {
				if len(trig.P()) > 0 {
					nonEmptyTriggers = append(nonEmptyTriggers, trig)
				}
			}
			var patterns []*z3.Pattern
			if len(nonEmptyTriggers) > 0 {
				// ME: Maybe we should simplify trigger terms here? There is some evidence that Z3 does this
				// automatically when used via stdio, and it sometimes makes triggers valid that would otherwise be
				// rejected. On the other hand, it's not at all obvious that simplification does not change the shape
				// of a trigger term, which would not be what we want.
				patterns = rt.Map1(nonEmptyTriggers, func(t *Trigger) *z3.Pattern {
					return x.ctx.MkPattern(rt.Map1(t.P(), func(trm Term) z3.Expr { return x.ConvertTerm(trm) })...)
				})
			} else {
				patterns = nil
			}
			weightValue := weight.GetOrElse(func() int { return 1 })
			if _, isForall := quant.(*ForallT); isForall {
				res = x.ctx.MkForall(qvarExprs, TermToZ3APIConverterObj.AsBool(x.ConvertTerm(body)), weightValue, patterns, nil, x.ctx.MkSymbol(name), nil)
			} else {
				res = x.ctx.MkExists(qvarExprs, TermToZ3APIConverterObj.AsBool(x.ConvertTerm(body)), weightValue, patterns, nil, x.ctx.MkSymbol(name), nil)
			}
		}

	/* Booleans */

	case *Not:
		res = x.ctx.MkNot(TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t.P())))
	case *And:
		args := rt.Map1(t.Ts(), func(t Term) z3.Expr { return TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t)) })
		res = x.ctx.MkAnd(args...)
	case *Or:
		args := rt.Map1(t.Ts(), func(t Term) z3.Expr { return TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t)) })
		res = x.ctx.MkOr(args...)
	case *Implies:
		res = x.ctx.MkImplies(TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t.P1())))
	case *Iff:
		t0 := TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t.P0()))
		t1 := TermToZ3APIConverterObj.AsBool(x.ConvertTerm(t.P1()))
		implication1 := x.ctx.MkImplies(t0, t1)
		implication2 := x.ctx.MkImplies(t1, t0)
		res = x.ctx.MkAnd(implication1, implication2)
	case *BuiltinEquals:
		res = x.ctx.MkEq(x.ConvertTerm(t.P0()), x.ConvertTerm(t.P1()))
	case *CustomEquals:
		switch t.P0().Sort().(type) {
		case *Seq:
			res = x.CreateApp("Seq_equal", []Term{t.P0(), t.P1()}, t.Sort())
		case *Set:
			res = x.CreateApp("Set_equal", []Term{t.P0(), t.P1()}, t.Sort())
		case *Multiset:
			res = x.CreateApp("Multiset_equal", []Term{t.P0(), t.P1()}, t.Sort())
		case *Map:
			res = x.CreateApp("Map_equal", []Term{t.P0(), t.P1()}, t.Sort())
		default:
			panic(rt.NewRuntimeException("Don't know how to translate equality between symbols " + rt.Str(t.P0().Sort()) + "-typed terms"))
		}

	/* Arithmetic */

	case *Minus:
		res = x.ctx.MkSub(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *Plus:
		res = x.ctx.MkAdd(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *Times:
		res = x.ctx.MkMul(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *Div:
		res = x.ctx.MkDiv(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *Mod:
		res = x.ctx.MkMod(TermToZ3APIConverterObj.AsInt(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsInt(x.ConvertTerm(t.P1())))

	/* Arithmetic comparisons */

	case *Less:
		res = x.ctx.MkLt(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *AtMost:
		res = x.ctx.MkLe(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *AtLeast:
		res = x.ctx.MkGe(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *Greater:
		res = x.ctx.MkGt(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))

	/* Permissions */

	case *FullPermT:
		res = x.ctx.MkReal(1)
	case *NoPermT:
		res = x.ctx.MkReal(0)
	case *FractionPermLiteral:
		r := t.Literal()
		res = x.ctx.MkDiv(x.ConvertToReal(IntLiteralObj.Apply(r.Numerator())), x.ConvertToReal(IntLiteralObj.Apply(r.Denominator())))
	case *FractionPerm:
		res = x.ctx.MkDiv(x.ConvertToReal(t.N()), x.ConvertToReal(t.D()))
	case *PermLess:
		res = x.ctx.MkLt(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *PermAtMost:
		res = x.ctx.MkLe(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *PermPlus:
		res = x.ctx.MkAdd(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *PermMinus:
		res = x.ctx.MkSub(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *PermTimes:
		res = x.ctx.MkMul(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *IntPermTimes:
		res = x.ctx.MkMul(TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P0())), TermToZ3APIConverterObj.AsArith(x.ConvertTerm(t.P1())))
	case *PermIntDiv:
		res = x.ctx.MkDiv(x.ConvertToReal(t.P0()), x.ConvertToReal(t.P1()))
	case *PermPermDiv:
		res = x.ctx.MkDiv(x.ConvertToReal(t.P0()), x.ConvertToReal(t.P1()))
	case *PermMin:
		/*
			   (define-fun $Perm.min ((p1 $Perm) (p2 $Perm)) Real
			(ite (<= p1 p2) p1 p2))
		*/
		e0 := TermToZ3APIConverterObj.AsArith(x.Convert(t.P0()))
		e1 := TermToZ3APIConverterObj.AsArith(x.Convert(t.P1()))
		res = x.ctx.MkITE(x.ctx.MkLe(e0, e1), e0, e1)
	case *IsValidPermVal:
		/*
			(define-fun $Perm.isValidVar ((p $Perm)) Bool
				(<= $Perm.No p))
		*/
		res = x.ctx.MkLe(x.ctx.MkReal(0), TermToZ3APIConverterObj.AsArith(x.Convert(t.t)))
	case *IsReadPermVar:
		/*
			(define-fun $Perm.isReadVar ((p $Perm)) Bool
			 (and ($Perm.isValidVar p)
			 (not (= p $Perm.No))))
		*/
		res = x.ctx.MkLt(x.ctx.MkReal(0), TermToZ3APIConverterObj.AsArith(x.Convert(t.V()))) // simplified
		//ctx.mkAnd(ctx.mkLe(ctx.mkReal(0), asArith(convert(v))),
		//  ctx.mkNot(ctx.mkEq(asArith(convert(v)), ctx.mkReal(0))))

	/* Sequences */

	case *SeqRanged:
		res = x.CreateApp("Seq_range", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqSingleton:
		res = x.CreateApp("Seq_singleton", []Term{t.P()}, term.Sort())
	case *SeqAppend:
		res = x.CreateApp("Seq_append", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqLength:
		res = x.CreateApp("Seq_length", []Term{t.P()}, term.Sort())
	case *SeqAt:
		res = x.CreateApp("Seq_index", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqTake:
		res = x.CreateApp("Seq_take", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqDrop:
		res = x.CreateApp("Seq_drop", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqIn:
		res = x.CreateApp("Seq_contains", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqInTrigger:
		res = x.CreateApp("Seq_contains_trigger", []Term{t.P0(), t.P1()}, term.Sort())
	case *SeqUpdate:
		res = x.CreateApp("Seq_update", []Term{t.T0(), t.T1(), t.T2()}, term.Sort())

	/* Sets */

	case *SingletonSet:
		res = x.CreateApp("Set_singleton", []Term{t.P()}, t.Sort())
	case *SetAdd:
		res = x.CreateApp("Set_unionone", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetCardinality:
		res = x.CreateApp("Set_card", []Term{t.P()}, t.Sort())
	case *SetDifference:
		res = x.CreateApp("Set_difference", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetIntersection:
		res = x.CreateApp("Set_intersection", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetUnion:
		res = x.CreateApp("Set_union", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetIn:
		res = x.CreateApp("Set_in", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetSubset:
		res = x.CreateApp("Set_subset", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetDisjoint:
		res = x.CreateApp("Set_disjoint", []Term{t.P0(), t.P1()}, t.Sort())

	/* Multisets */

	case *SingletonMultiset:
		res = x.CreateApp("Multiset_singleton", []Term{t.P()}, t.Sort())
	case *MultisetAdd:
		res = x.CreateApp("Multiset_unionone", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetCardinality:
		res = x.CreateApp("Multiset_card", []Term{t.P()}, t.Sort())
	case *MultisetDifference:
		res = x.CreateApp("Multiset_difference", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetIntersection:
		res = x.CreateApp("Multiset_intersection", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetUnion:
		res = x.CreateApp("Multiset_union", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetSubset:
		res = x.CreateApp("Multiset_subset", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetCount:
		res = x.CreateApp("Multiset_count", []Term{t.P0(), t.P1()}, t.Sort())

	/* Maps */

	case *MapCardinality:
		res = x.CreateApp("Map_card", []Term{t.P()}, t.Sort())
	case *MapDomain:
		res = x.CreateApp("Map_domain", []Term{t.P()}, t.Sort())
	case *MapRange:
		res = x.CreateApp("Map_values", []Term{t.P()}, t.Sort())
	case *MapLookup:
		res = x.CreateApp("Map_apply", []Term{t.Base(), t.Key()}, t.Sort())
	case *MapUpdate:
		res = x.CreateApp("Map_update", []Term{t.Base(), t.Key(), t.Value()}, t.Sort())

	/* Quantified Permissions */

	case *Domain:
		res = x.CreateApp("$FVF.domain_"+t.Field(), []Term{t.Fvf()}, term.Sort())
	case *HasDomain:
		res = x.CreateApp("$FVF.has_domain_"+t.Field(), []Term{t.Fvf()}, term.Sort())
	case *Lookup:
		res = x.CreateApp("$FVF.lookup_"+t.Field(), []Term{t.Fvf(), t.At()}, term.Sort())
	case *FieldTrigger:
		var args []Term
		if _, isFVF := t.Fvf().Sort().(*FieldValueFunction); isFVF {
			args = []Term{LookupObj.Apply(rt.T3[string, Term, Term](t.Field(), t.Fvf(), t.At())), t.At()}
		} else {
			args = []Term{t.Fvf(), t.At()}
		}
		res = x.CreateApp("$FVF.loc_"+t.Field(), args, term.Sort())
	case *PermLookup:
		res = x.CreateApp("$FVF.perm_"+t.Field(), []Term{t.Pm(), t.At()}, term.Sort())
	case *PredicateDomain:
		res = x.CreateApp("$PSF.domain_"+t.Predname(), []Term{t.Psf()}, term.Sort())
	case *HasPredicateDomain:
		res = x.CreateApp("$PSF.has_domain_"+t.Predname(), []Term{t.Psf()}, term.Sort())
	case *PredicateLookup:
		snap := ToSnapTree.Apply(t.Args())
		res = x.CreateApp("$PSF.lookup_"+t.Predname(), []Term{t.Psf(), snap}, term.Sort())
	case *PredicateTrigger:
		snap := ToSnapTree.Apply(t.Args())
		res = x.CreateApp("$PSF.loc_"+t.Predname(), []Term{PredicateLookupObj.Apply(rt.T3[string, Term, []Term](t.Predname(), t.Psf(), t.Args())), snap}, term.Sort())
	case *PredicatePermLookup:
		snap := ToSnapTree.Apply(t.Args())
		res = x.CreateApp("$PSF.perm_"+t.Predname(), []Term{t.Pm(), snap}, term.Sort())

	/* Other terms */

	case *First:
		firstFunc := x.firstFunc
		res = x.ctx.MkApp(firstFunc, x.ConvertTerm(t.P()))
	case *Second:
		secondFunc := x.secondFunc
		res = x.ctx.MkApp(secondFunc, x.ConvertTerm(t.P()))
	case *Combine:
		combineConstructor := x.combineConstructor
		res = x.ctx.MkApp(combineConstructor, x.ConvertTerm(t.P0()), x.ConvertTerm(t.P1()))
	case *SortWrapper:
		res = x.CreateApp(x.ConvertId(SortWrapperId.Apply(t.T().Sort(), t.To()), true), []Term{t.T()}, t.To())
	case *Distinct:
		args := rt.Map1(t.Symbols().ToSeq(), func(s *DomainFun) z3.Expr {
			return x.ctx.MkConst(x.ConvertId(s.Id(), true), x.ConvertSort(s.ResultSort()))
		})
		res = x.ctx.MkDistinct(args...)
	case *Let:
		res = x.Convert(t.Body().Replace3(rt.MapOf(rt.Map1(t.Bindings().Entries(), func(b rt.Tuple2[*Var, Term]) rt.Tuple2[Term, Term] {
			return rt.T2[Term, Term](b.F1, b.F2)
		})...)))
	case *MWSFLookup:
		res = x.CreateApp("MWSF_apply", []Term{t.Mwsf(), t.Snap()}, Snap)
	case *MagicWandToken:
		res = x.CreateApp("MW_token", []Term{t.Mwsf(), t.SnapLhs()}, Bool)
	case *MagicWandChunkTerm:
		panic(rt.NewRuntimeException("Unexpected term " + rt.Str(term) + " cannot be translated to SMTLib code"))
	default:
		panic(rt.NewRuntimeException("Unexpected term " + rt.Str(term) + " cannot be translated to SMTLib code"))
	}
	x.termCache.Put(term, res)
	return res
}

func (x *TermToZ3APIConverter) CreateApp(functionName string, args []Term, outSort Sort) z3.Expr {
	argSorts := rt.Map1(args, func(a Term) Sort { return a.Sort() })
	funcDecl := x.GetFuncDecl(functionName, outSort, argSorts)
	return x.ctx.MkApp(funcDecl, rt.Map1(args, func(a Term) z3.Expr { return x.ConvertTerm(a) })...)
}

func (x *TermToZ3APIConverter) GetFuncDecl(name string, resSort Sort, argSorts []Sort) *z3.FuncDecl {
	key := rt.Tuple3[string, []Sort, Sort]{F1: name, F2: argSorts, F3: resSort}
	if e, ok := x.funcDeclCache.Lookup(key); ok {
		return e
	}
	res := x.ctx.MkFuncDecl(name, rt.Map1(argSorts, func(a Sort) z3.Sort { return x.ConvertSort(a) }), x.ConvertSort(resSort))
	x.funcDeclCache.Put(key, res)
	return res
}

func (x *TermToZ3APIConverter) CreateSMTApp(functionName string, args []Term) z3.Expr {
	// workaround: since we cannot create a function application with just the name, we let Z3 parse
	// a string that uses the function, take the AST, and get the func decl from there, so that we can
	// programmatically create a func app.

	argSorts := rt.Map1(args, func(a Term) Sort { return a.Sort() })
	cacheKey := rt.Tuple2[string, []Sort]{F1: functionName, F2: argSorts}
	var decl *z3.FuncDecl
	var additionalArgs []z3.Expr
	if cached, ok := x.smtFuncDeclCache.Lookup(cacheKey); ok {
		decl = cached.F1
		additionalArgs = cached.F2
	} else {
		declPreamble := "(define-sort $Perm () Real) " // ME: Re-declare the Perm sort.
		// ME: The parsing happens in a fresh context that doesn't know any of our current declarations.
		// In principle, it might be necessary to re-declare all sorts we're using anywhere. However, I don't see how there
		// could be any Z3 internal functions that exist for those custom sorts. For the Real (i.e., Perm) sort, however,
		// such functions exist. So we re-declare *only* this sort.
		declsParts := []string{}
		for i, a := range args {
			declsParts = append(declsParts, "(declare-const workaround"+rt.Str(i)+" "+x.smtlibConverter.Convert2(a.Sort())+")")
		}
		decls := declPreamble + rt.MkString(declsParts, "", " ", "")
		var funcAppString string
		if len(args) > 0 {
			names := []string{}
			for i := 0; i < len(args); i++ {
				names = append(names, "workaround"+rt.Str(i))
			}
			funcAppString = "(" + functionName + " " + rt.MkString(names, "", " ", "") + ")"
		} else {
			funcAppString = functionName
		}
		assertion := decls + " (assert (= " + funcAppString + " " + funcAppString + "))"
		workaround := x.ctx.ParseSMTLIB2String(assertion, nil, nil, nil, nil)
		app := workaround[0].GetArgs()[0]
		decl = TermToZ3APIConverterObj.AsFuncDecl(app.GetFuncDecl())
		if decl.GetArity() > len(args) {
			// the function name we got wasn't just a function name but also contained a first argument.
			// this happens with float operations where functionName contains a rounding mode.
			all := app.GetArgs()
			additionalArgs = rt.Map1(all[:decl.GetArity()-len(args)], func(a z3.Expr) z3.Expr { return TermToZ3APIConverterObj.AsAny(a) })
		} else {
			additionalArgs = []z3.Expr{}
		}
		x.smtFuncDeclCache.Put(cacheKey, rt.T2(decl, additionalArgs))
	}

	actualArgs := append([]z3.Expr{}, additionalArgs...)
	for _, a := range args {
		actualArgs = append(actualArgs, TermToZ3APIConverterObj.AsAny(x.ConvertTerm(a)))
	}
	return x.ctx.MkApp(decl, actualArgs...)
}

func (x *TermToZ3APIConverter) ConvertToReal(t Term) z3.Expr {
	if _, isInt := t.Sort().(*IntT); isInt {
		return x.ctx.MkInt2Real(TermToZ3APIConverterObj.AsInt(x.ConvertTerm(t)))
	}
	return TermToZ3APIConverterObj.AsReal(x.ConvertTerm(t))
}

func (x *TermToZ3APIConverter) Render(id Identifier, sanitizeIdentifier bool) string {
	var repr string
	switch v := id.(type) {
	case *SimpleIdentifier:
		repr = v.Name()
	case *SuffixedIdentifier:
		repr = x.Render(v.Prefix(), false) + v.Separator() + v.Suffix()
	case *SortBasedIdentifier:
		formatted := []any{}
		for _, s := range v.Sorts() {
			formatted = append(formatted, rt.Str(x.Convert2(s)))
		}
		repr = fmt.Sprintf(v.Template(), formatted...)
	default:
		panic(rt.NewMatchError(id))
	}
	if sanitizeIdentifier {
		return x.sanitize(repr)
	}
	return repr
}

func (x *TermToZ3APIConverter) sanitize(str string) string {
	return x.sanitizedNamesCache.GetOrElseUpdate(str, func() string { return x.nameSanitizer.Sanitize(str) })
}

func (x *TermToZ3APIConverter) Start() {
	x.sanitizedNamesCache = rt.NewMutMap[string, string]()
	x.smtlibConverter.Start()
}

func (x *TermToZ3APIConverter) Reset() {
	x.ctx = nil
	x.smtlibConverter.Reset()
	x.sanitizedNamesCache.Clear()
	x.macros.Clear()
	x.funcDeclCache.Clear()
	x.smtFuncDeclCache.Clear()
	x.sortCache.Clear()
	x.termCache.Clear()
	x.unitConstructor = nil
	x.combineConstructor = nil
	x.firstFunc = nil
	x.secondFunc = nil
	x.snapSort = nil
}

func (x *TermToZ3APIConverter) Stop() {
	if x.sanitizedNamesCache != nil {
		x.sanitizedNamesCache.Clear()
	}
}

func (x *TermToZ3APIConverter) ConvertSanitized(s Sort) z3.Sort { return x.ConvertSort(s) }

// TermToZ3APIConverterObjT is the companion object viper.silicon.decider.TermToZ3APIConverter.
type TermToZ3APIConverterObjT struct{ _ byte }

var TermToZ3APIConverterObj = &TermToZ3APIConverterObjT{}

// SnapMarker is the sealed trait TermToZ3APIConverter.SnapMarker.
//
// Since Z3 4.9, the Java API's datatype-related classes carry a type parameter that only serves to distinguish
// different datatype sorts on the Java type level; it is unrelated to Z3's own type system and erased at runtime.
// We use this marker for the (single) datatype we declare, namely $Snap.
type SnapMarker interface {
	Is_SnapMarker()
}

/* Z3's Java API is generic in the sort of an expression, but Silicon's terms are only sorted on the Silicon level,
 * so all conversion functions return expressions of an unknown sort. The following helpers re-attach the sort
 * information that the caller (i.e., the shape of the term being converted) guarantees. Since the type parameters
 * are erased, these casts always succeed; they are checked by Z3 itself when the expression is created.
 */

func (*TermToZ3APIConverterObjT) AsAny(e z3.Expr) z3.Expr                { return e }
func (*TermToZ3APIConverterObjT) AsBool(e z3.Expr) z3.Expr               { return e }
func (*TermToZ3APIConverterObjT) AsArith(e z3.Expr) z3.Expr              { return e }
func (*TermToZ3APIConverterObjT) AsInt(e z3.Expr) z3.Expr                { return e }
func (*TermToZ3APIConverterObjT) AsReal(e z3.Expr) z3.Expr               { return e }
func (*TermToZ3APIConverterObjT) AsFuncDecl(f *z3.FuncDecl) *z3.FuncDecl { return f }
