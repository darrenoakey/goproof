// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/TermToSMTLib2Converter.scala

package silicon

import (
	"fmt"
	"math/big"
	"strconv"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// TermToSMTLib2Converter is the class viper.silicon.decider.TermToSMTLib2Converter.
// It extends silver.FastPrettyPrinterBase (embedded as silver.FastPrettyPrinterBaseBase); the operators
// <>, <+> and <@> are silver.ContCat, silver.ContPlus and silver.ContCatLinebreak.
type TermToSMTLib2Converter struct {
 sourceSMT *sourceSMTTermConverterOwner
	silver.FastPrettyPrinterBaseBase
	defaultIndent int
	defaultWidth  int

	uninitialized rt.Lazy[silver.Cont]

	sanitizedNamesCache *rt.MutMap[string, string]
	nameSanitizer       NameSanitizer
}

func (*TermToSMTLib2Converter) Is_TermToSMTLib2Converter() {}

func (*TermToSMTLib2Converter) Is_TermConverter() {}

func NewTermToSMTLib2Converter() *TermToSMTLib2Converter {
	x := &TermToSMTLib2Converter{}
	x.InitSelf(x)
	x.defaultIndent = 2
	x.defaultWidth = 80
	x.nameSanitizer = NewSmtlibNameSanitizer()
	return x
}

func (x *TermToSMTLib2Converter) DefaultIndent() int { if x.sourceSMT!=nil{x.requireSourceSMT()}; return x.defaultIndent }

func (x *TermToSMTLib2Converter) DefaultWidth() int { if x.sourceSMT!=nil{x.requireSourceSMT()}; return x.defaultWidth }

func (x *TermToSMTLib2Converter) Uninitialized() silver.Cont {
 x.requireOrdinarySMT()
	return x.uninitialized.Get(func() silver.Cont { return x.Value("<not initialized>") })
}

func (x *TermToSMTLib2Converter) NameSanitizer() NameSanitizer { if x.sourceSMT!=nil{x.requireSourceSMT()}; return x.nameSanitizer }

func (x *TermToSMTLib2Converter) Convert(term Term) string {
 if x.sourceSMT!=nil{v,k:=sourceSMTConvertTerm(x,term);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMT term render unavailable"})};return v};sourceTermNativeGuard(term)
	return x.Pretty(x.defaultWidth, x.Render3(term))
}

func (x *TermToSMTLib2Converter) Convert2(s Sort) string {
 if x.sourceSMT!=nil{v,k:=sourceSMTConvertSort(x,s,false);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMT sort render unavailable"})};return v}
	return x.Pretty(x.defaultWidth, x.Render(s))
}

func (x *TermToSMTLib2Converter) ConvertSanitized(s Sort) string {
 if x.sourceSMT!=nil{v,k:=sourceSMTConvertSort(x,s,true);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMT sort render unavailable"})};return v}
	return x.Pretty(x.defaultWidth, x.DoRender(s, true))
}

func (x *TermToSMTLib2Converter) Convert3(d Decl) string {
 if x.sourceSMT!=nil{v,k:=sourceSMTConvertDecl(x,d);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMT declaration render unavailable"})};return v};sourceTermNativeGuard(d)
	return x.Pretty(x.defaultWidth, x.Render2(d))
}

// Render renders a sort without forced sanitising of user sort names.
func (x *TermToSMTLib2Converter) Render(sort Sort) silver.Cont {
 x.requireOrdinarySMT()
	return x.DoRender(sort, false)
}

func (x *TermToSMTLib2Converter) DoRender(sort Sort, alwaysSanitize bool) silver.Cont {
 x.requireOrdinarySMT()
	switch s := sort.(type) {
	case *IntT:
		return x.Text("Int")
	case *BoolT:
		return x.Text("Bool")
	case *PermT:
		return x.Text("$Perm")
	case *SnapT:
		return x.Text("$Snap")
	case *RefT:
		return x.Text("$Ref")
	case *Map:
		return silver.ContCat(silver.ContCat(silver.ContCat(silver.ContCat(silver.ContCat(x.Text("Map"), x.Text("<")), x.DoRender(s.KeySort(), true)), x.Text("~_")), x.DoRender(s.ValueSort(), true)), x.Text(">"))
	case *Seq:
		return silver.ContCat(silver.ContCat(x.Text("Seq<"), x.DoRender(s.ElementsSort(), true)), x.Text(">"))
	case *Set:
		return silver.ContCat(silver.ContCat(x.Text("Set<"), x.DoRender(s.ElementsSort(), true)), x.Text(">"))
	case *Multiset:
		return silver.ContCat(silver.ContCat(x.Text("Multiset<"), x.DoRender(s.ElementsSort(), true)), x.Text(">"))
	case HeapSort:
		return silver.ContCat(silver.ContCat(x.Text("$Hp<"), x.DoRender(s.ValueSort(), true)), x.Text(">"))
	case *PredHeapSortT:
		return x.Text("$Hp<$Pred>")
	case *PredMaskSortT:
		return x.Text("$Hp<$PredMask>")
	case *WandHeapSortT:
		return x.Text("$Hp<$MWSF>")
	case *UserSort:
		return x.Text(x.Render6(s.Id(), true))
	case *SMTSort:
		if alwaysSanitize {
			return x.Text(x.Render6(s.Id(), true))
		}
		return x.Text(s.Id().Name())
	case *UnitT:
		/* Sort Unit corresponds to Scala's Unit type and is used, e.g., as the
		 * domain sort of nullary functions.
		 */
		return x.Text("")
	case *FieldValueFunction:
		return silver.ContCat(silver.ContCat(x.Text("$FVF<"), x.Text(s.FieldName())), x.Text(">"))
	case *PredicateSnapFunction:
		return silver.ContCat(silver.ContCat(x.Text("$PSF<"), x.Text(s.PredName())), x.Text(">"))
	case *FieldPermFunction:
		return x.Text("$FPM")
	case *PredicatePermFunction:
		return x.Text("$PPM")
	case *MagicWandSnapFunctionT:
		return x.Text("$MWSF")
	}
	panic(rt.NewMatchError(sort))
}

// Render2 renders a declaration.
func (x *TermToSMTLib2Converter) Render2(decl Decl) silver.Cont {
 x.requireOrdinarySMT();sourceTermNativeGuard(decl)
	switch d := decl.(type) {
	case *SortDecl:
		return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("declare-sort"), x.Render(d.Sort())), x.Text("0")))

	case *FunctionDecl:
		fun := d.Func()
		idDoc := x.Text(x.Render6(fun.Id(), true))
		argSortsDoc := []silver.Cont{}
		for _, s := range fun.ArgSorts() {
			argSortsDoc = append(argSortsDoc, x.Render(s))
		}
		resultSortDoc := x.Render(fun.ResultSort())

		if len(argSortsDoc) == 0 {
			return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("declare-const"), idDoc), resultSortDoc))
		}
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(x.Text("declare-fun"), idDoc), x.Parens(x.Ssep(argSortsDoc, x.Space()))), resultSortDoc))

	case *SortWrapperDecl:
		//      val id = Identifier(sortWrapperName(from, to))
		id := d.Id()
		fct := FunctionDeclObj.Apply(FunObj.Apply3(id, d.From(), d.To()))

		return x.Render2(fct)

	case *MacroDecl:
		idDoc := x.Text(x.Render6(d.Id(), true))
		argDocs := []silver.Cont{}
		for _, v := range d.Args() {
			argDocs = append(argDocs, x.Parens(silver.ContPlus(x.Text(x.Render6(v.Id(), true)), x.Render(v.Sort()))))
		}
		bodySortDoc := x.Render(d.Body().Sort())
		bodyDoc := x.Render3(d.Body())

		return x.Parens(silver.ContCat(silver.ContPlus(silver.ContPlus(silver.ContPlus(x.Text("define-fun"), idDoc), x.Parens(x.Ssep(argDocs, x.Space()))), bodySortDoc), x.Nest(x.defaultIndent, silver.ContCat(x.Line2(), bodyDoc))))
	}
	panic(rt.NewMatchError(decl))
}

func (x *TermToSMTLib2Converter) renderHeapType(s Sort) silver.Cont {
 x.requireOrdinarySMT()
	switch t := s.(type) {
	case HeapSort:
		return x.DoRender(t.ValueSort(), true)
	case *PredHeapSortT:
		return x.Text("$Pred")
	case *PredMaskSortT:
		return x.Text("$PredMask")
	case *WandHeapSortT:
		return x.Text("$MWSF")
	}
	panic(rt.NewMatchError(s))
}

// Render3 renders a term.
func (x *TermToSMTLib2Converter) Render3(term Term) silver.Cont {
 x.requireOrdinarySMT();sourceTermNativeGuard(term)
	if hvr, ok := term.(HasVarRepr); ok && hvr.VarRepr().IsDefined() {
		return x.Render3(hvr.VarRepr().Get())
	}

	switch t := term.(type) {
	case Literal:
		return x.Render5(t)

	case *Ite:
		return x.RenderNAryOp("ite", t.T0(), t.T1(), t.T2())

	case *Var:
		return x.Text(x.Render6(t.Id(), true))

	case Application[Applicable]:
		if _, ok := t.Applicable().(*SMTFun); ok {
			return x.RenderSMTApp(t.Applicable().Id().Name(), t.Args(), t.Sort())
		}
		return x.RenderApp(t.Applicable().Id().Name(), t.Args(), t.Sort())

	/* Handle quantifiers that have at most one trigger set */
	case *Quantification:
		docBody := x.Render3(t.Body())

		if len(t.Vars()) > 0 {
			docVars := []silver.Cont{}
			for _, v := range t.Vars() {
				docVars = append(docVars, x.Parens(silver.ContPlus(x.Text(x.Render6(v.Id(), true)), x.Render(v.Sort()))))
			}
			docVarsStr := x.Ssep(docVars, x.Space())
			docQuant := x.Render4(t.Q())

			// Render only triggers with non-empty terms since cvc5 breaks on
			// empty patterns (i.e. :pattern ()).
			renderedTriggerTerms := []silver.Cont{}
			for _, trigger := range t.Triggers() {
				if len(trigger.P()) > 0 {
					ds := []silver.Cont{}
					for _, p := range trigger.P() {
						ds = append(ds, x.Render3(p))
					}
					renderedTriggerTerms = append(renderedTriggerTerms, x.Ssep(ds, x.Space()))
				}
			}

			var docTriggers silver.Cont
			if len(renderedTriggerTerms) == 0 {
				docTriggers = x.Nil()
			} else {
				ds := []silver.Cont{}
				for _, d := range renderedTriggerTerms {
					ds = append(ds, silver.ContPlus(x.Text(":pattern"), x.Parens(d)))
				}
				docTriggers = x.Ssep(ds, x.Line2())
			}

			var docQid silver.Cont
			if t.Name() == "" {
				docQid = x.Nil()
			} else {
				docQid = x.Text(":qid |" + t.Name() + "|")
			}

			var docWeight silver.Cont
			if t.Weight().IsDefined() {
				docWeight = silver.ContPlus(silver.ContCat(x.Line2(), x.Text(":weight")), x.Text(strconv.Itoa(t.Weight().Get())))
			} else {
				docWeight = x.Nil()
			}

			// Omit annotation for empty name and triggers since cvc5 fails
			// for annotations containing zero attributes (Z3 simply ignores it).
			if t.Name() == "" && len(t.Triggers()) == 0 {
				return x.Parens(silver.ContPlus(silver.ContPlus(docQuant, x.Parens(docVarsStr)), x.Nest(x.defaultIndent, silver.ContCat(silver.ContCat(x.Line2(), docBody), docWeight))))
			}
			return x.Parens(silver.ContPlus(silver.ContPlus(docQuant, x.Parens(docVarsStr)), x.Parens(silver.ContCat(x.Text("!"), x.Nest(x.defaultIndent, silver.ContCat(silver.ContCat(silver.ContCat(silver.ContCat(silver.ContCat(silver.ContCat(x.Line2(), docBody), x.Line2()), docTriggers), x.Line2()), docQid), docWeight))))))
		}
		// TODO: This seems like a hack.
		//       It would be better to avoid creating quantifications with no variables in the first place.
		return silver.ContCatLinebreak(x.Text(fmt.Sprintf("; WARNING: Got invalid quantifier: %s", rt.Str(term))), docBody)

	/* Booleans */

	case *Not:
		return x.RenderUnaryOp("not", t)
	case *PermNegation:
		return x.RenderUnaryOp("-", t)
	case *And:
		return x.RenderNAryOp("and", t.Ts()...)
	case *Or:
		return x.RenderNAryOp("or", t.Ts()...)
	case *Implies:
		return x.RenderBinaryOp("=>", t)
	case *Iff:
		implication1 := ImpliesObj.Apply(rt.T2[Term, Term](t.P0(), t.P1()))
		implication2 := ImpliesObj.Apply(rt.T2[Term, Term](t.P1(), t.P0()))
		iff := AndObj.Apply2([]Term{implication1, implication2})
		return x.Render3(iff)
	case *BuiltinEquals:
		return x.RenderBinaryOp("=", t)

	case *CustomEquals:
		switch t.P0().Sort().(type) {
		case *Seq:
			return x.RenderBinaryOp("Seq_equal", t)
		case *Set:
			return x.RenderApp("Set_equal", []Term{t.P0(), t.P1()}, t.Sort())
		case *Multiset:
			return x.RenderApp("Multiset_equal", []Term{t.P0(), t.P1()}, t.Sort())
		case *Map:
			return x.RenderApp("Map_equal", []Term{t.P0(), t.P1()}, t.Sort())
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Don't know how to translate equality between symbols %s-typed terms", rt.Str(t.P0().Sort()))))
		}

	/* Arithmetic */

	case *Minus:
		return x.RenderBinaryOp("-", t)
	case *Plus:
		return x.RenderBinaryOp("+", t)
	case *Times:
		return x.RenderBinaryOp("*", t)
	case *Div:
		return x.RenderBinaryOp("div", t)
	case *Mod:
		return x.RenderBinaryOp("mod", t)

	/* Arithmetic comparisons */

	case *Less:
		return x.RenderBinaryOp("<", t)
	case *AtMost:
		return x.RenderBinaryOp("<=", t)
	case *AtLeast:
		return x.RenderBinaryOp(">=", t)
	case *Greater:
		return x.RenderBinaryOp(">", t)

	/* Permissions */

	case *FullPermT:
		return x.Text("$Perm.Write")
	case *NoPermT:
		return x.Text("$Perm.No")
	case *FractionPermLiteral:
		r := t.Literal()
		return x.RenderBinaryOp2("/", x.RenderAsReal(IntLiteralObj.Apply(r.Numerator())), x.RenderAsReal(IntLiteralObj.Apply(r.Denominator())))
	case *FractionPerm:
		return x.RenderBinaryOp2("/", x.RenderAsReal(t.N()), x.RenderAsReal(t.D()))
	case *PermLess:
		return x.RenderBinaryOp2("<", x.Render3(t.P0()), x.Render3(t.P1()))
	case *PermAtMost:
		return x.RenderBinaryOp2("<=", x.Render3(t.P0()), x.Render3(t.P1()))
	case *PermPlus:
		return x.RenderBinaryOp2("+", x.RenderAsReal(t.P0()), x.RenderAsReal(t.P1()))
	case *PermMinus:
		return x.RenderBinaryOp2("-", x.RenderAsReal(t.P0()), x.RenderAsReal(t.P1()))
	case *PermTimes:
		return x.RenderBinaryOp2("*", x.RenderAsReal(t.P0()), x.RenderAsReal(t.P1()))
	case *IntPermTimes:
		return x.RenderBinaryOp2("*", x.RenderAsReal(t.P0()), x.RenderAsReal(t.P1()))
	case *PermIntDiv:
		return x.RenderBinaryOp2("/", x.RenderAsReal(t.P0()), x.RenderAsReal(t.P1()))
	case *PermPermDiv:
		return x.RenderBinaryOp2("/", x.RenderAsReal(t.P0()), x.RenderAsReal(t.P1()))
	case *PermMin:
		return x.RenderBinaryOp2("$Perm.min", x.Render3(t.P0()), x.Render3(t.P1()))
	case *IsValidPermVal:
		return x.Parens(silver.ContPlus(x.Text("$Perm.isValidVar"), x.Render3(t.T())))
	case *IsReadPermVar:
		return x.Parens(silver.ContPlus(x.Text("$Perm.isReadVar"), x.Render3(t.V())))

	/* Sequences */

	case *SeqRanged:
		return x.RenderBinaryOp2("Seq_range", x.Render3(t.P0()), x.Render3(t.P1()))
	case *SeqSingleton:
		return x.Parens(silver.ContPlus(x.Text("Seq_singleton"), x.Render3(t.P())))
	case *SeqAppend:
		return x.RenderBinaryOp("Seq_append", t)
	case *SeqLength:
		return x.RenderUnaryOp("Seq_length", t)
	case *SeqAt:
		return x.RenderBinaryOp("Seq_index", t)
	case *SeqTake:
		return x.RenderBinaryOp("Seq_take", t)
	case *SeqDrop:
		return x.RenderBinaryOp("Seq_drop", t)
	case *SeqIn:
		return x.RenderBinaryOp("Seq_contains", t)
	case *SeqInTrigger:
		return x.RenderBinaryOp("Seq_contains_trigger", t)
	case *SeqUpdate:
		return x.RenderNAryOp("Seq_update", t.T0(), t.T1(), t.T2())

	/* Sets */

	case *SingletonSet:
		return x.RenderApp("Set_singleton", []Term{t.P()}, t.Sort())
	case *SetAdd:
		return x.RenderApp("Set_unionone", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetCardinality:
		return x.RenderApp("Set_card", []Term{t.P()}, t.Sort())
	case *SetDifference:
		return x.RenderApp("Set_difference", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetIntersection:
		return x.RenderApp("Set_intersection", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetUnion:
		return x.RenderApp("Set_union", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetIn:
		return x.RenderApp("Set_in", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetSubset:
		return x.RenderApp("Set_subset", []Term{t.P0(), t.P1()}, t.Sort())
	case *SetDisjoint:
		return x.RenderApp("Set_disjoint", []Term{t.P0(), t.P1()}, t.Sort())

	/* Multisets */

	case *SingletonMultiset:
		return x.RenderApp("Multiset_singleton", []Term{t.P()}, t.Sort())
	case *MultisetAdd:
		return x.RenderApp("Multiset_unionone", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetCardinality:
		return x.RenderApp("Multiset_card", []Term{t.P()}, t.Sort())
	case *MultisetDifference:
		return x.RenderApp("Multiset_difference", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetIntersection:
		return x.RenderApp("Multiset_intersection", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetUnion:
		return x.RenderApp("Multiset_union", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetSubset:
		return x.RenderApp("Multiset_subset", []Term{t.P0(), t.P1()}, t.Sort())
	case *MultisetCount:
		return x.RenderApp("Multiset_count", []Term{t.P0(), t.P1()}, t.Sort())

	/* Maps */

	case *MapCardinality:
		return x.RenderApp("Map_card", []Term{t.P()}, t.Sort())
	case *MapDomain:
		return x.RenderApp("Map_domain", []Term{t.P()}, t.Sort())
	case *MapRange:
		return x.RenderApp("Map_values", []Term{t.P()}, t.Sort())
	case *MapLookup:
		return x.RenderApp("Map_apply", []Term{t.P0(), t.P1()}, t.Sort())
	case *MapUpdate:
		return x.RenderApp("Map_update", []Term{t.Base(), t.Key(), t.Value()}, t.Sort())

	/* Quantified Permissions */

	case *Domain:
		return x.Parens(silver.ContPlus(silver.ContCat(x.Text("$FVF.domain_"), x.Text(t.Field())), x.Render3(t.Fvf())))

	case *HasDomain:
		return x.Parens(silver.ContPlus(silver.ContCat(x.Text("$FVF.has_domain_"), x.Text(t.Field())), x.Render3(t.Fvf())))

	case *Lookup: //fvf.sort match {
		//      case _: sorts.PartialFieldValueFunction =>
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$FVF.lookup_"), x.Text(t.Field())), x.Render3(t.Fvf())), x.Render3(t.At())))
		//      case _: sorts.TotalFieldValueFunction =>
		//        render(Apply(fvf, Seq(at)))
		//        parens("$FVF.lookup_" <> field <+> render(fvf) <+> render(at))
		//      case _ =>
		//        sys.error(s"Unexpected sort '${fvf.sort}' of field value function '$fvf' in lookup term '$term'")
		//    }

	case *FieldTrigger:
		var inner silver.Cont
		switch t.Fvf().Sort().(type) {
		case *FieldValueFunction:
			inner = silver.ContPlus(x.Render3(LookupObj.Apply(rt.T3(t.Field(), t.Fvf(), t.At()))), x.Render3(t.At()))
		default:
			inner = silver.ContPlus(x.Render3(t.Fvf()), x.Render3(t.At()))
		}
		return x.Parens(silver.ContPlus(silver.ContCat(x.Text("$FVF.loc_"), x.Text(t.Field())), inner))

	case *PermLookup:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$FVF.perm_"), x.Text(t.Field())), x.Render3(t.Pm())), x.Render3(t.At())))

	case *HeapLookup:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.get_"), x.renderHeapType(t.Heap().Sort())), x.Render3(t.Heap())), x.Render3(t.At())))

	case *HeapUpdate:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.update_"), x.renderHeapType(t.Heap().Sort())), x.Render3(t.Heap())), x.Render3(t.At())), x.Render3(t.Value())))

	case *HeapSingleton:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.singleton_"), x.renderHeapType(term.Sort())), x.Render3(t.At())), x.Render3(t.Value())))

	case *IdenticalOnKnownLocations:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.identicalOnKnown_"), x.renderHeapType(t.NewHeap().Sort())), x.Render3(t.OldHeap())), x.Render3(t.NewHeap())), x.Render3(t.Mask())))

	case *GoodMask:
		return x.Parens(silver.ContPlus(x.Text("$Hp.maskGood"), x.Render3(t.Mask())))

	case *GoodFieldMask:
		var b silver.Cont
		if t.Upper() {
			b = x.Text("true")
		} else {
			b = x.Text("false")
		}
		return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("$Hp.maskGoodField"), x.Render3(t.Mask())), b))

	case *DummyHeap:
		return silver.ContCat(x.Text("$Hp.default_"), x.renderHeapType(t.Sort()))

	case *MergeSingle:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.merge_single_"), x.renderHeapType(t.Heap().Sort())), x.Render3(t.Heap())), x.Render3(t.Mask())), x.Render3(t.Location())), x.Render3(t.Value())))

	case *MaskEq:
		return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("$Hp.maskEq"), x.Render3(t.M1())), x.Render3(t.M2())))

	case *MaskSum:
		return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("$Hp.maskSum"), x.Render3(t.M1())), x.Render3(t.M2())))

	case *MaskDiff:
		return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("$Hp.maskDiff"), x.Render3(t.M1())), x.Render3(t.M2())))

	case *MaskAdd:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(x.Text("$Hp.maskAdd"), x.Render3(t.Mask())), x.Render3(t.At())), x.Render3(t.Addition())))

	case *MergeHeaps:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.merge_"), x.renderHeapType(t.H1().Sort())), x.Render3(t.H1())), x.Render3(t.M1())), x.Render3(t.H2())), x.Render3(t.M2())))

	case *HeapsOverlap:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$Hp.overlap_"), x.renderHeapType(t.H1().Sort())), x.Render3(t.H1())), x.Render3(t.M1())), x.Render3(t.H2())), x.Render3(t.M2())))

	case *SnapToHeap:
		return x.Parens(silver.ContPlus(silver.ContCat(silver.ContCat(x.Text("$SortWrappers.$SnapTo$Heap<"), x.Text(resourceName(t.R()))), x.Text(">")), x.Render3(t.Snap())))

	case *HeapToSnap:
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(silver.ContCat(x.Text("$SortWrappers.$Heap<"), x.Text(resourceName(t.R()))), x.Text(">To$Snap")), x.Render3(t.Heap())), x.Render3(t.Mask())))

	case *PredicateDomain:
		return x.Parens(silver.ContPlus(silver.ContCat(x.Text("$PSF.domain_"), x.Text(t.Predname())), x.Render3(t.Psf())))

	case *HasPredicateDomain:
		return x.Parens(silver.ContPlus(silver.ContCat(x.Text("$PSF.has_domain_"), x.Text(t.Predname())), x.Render3(t.Psf())))

	case *PredicateLookup:
		snap := ToSnapTree.Apply(t.Args())
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$PSF.lookup_"), x.Text(t.Predname())), x.Render3(t.Psf())), x.Render3(snap)))

	case *PredicateTrigger:
		snap := ToSnapTree.Apply(t.Args())
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$PSF.loc_"), x.Text(t.Predname())), x.Render3(PredicateLookupObj.Apply(rt.T3(t.Predname(), t.Psf(), t.Args())))), x.Render3(snap)))

	case *PredicatePermLookup:
		snap := ToSnapTree.Apply(t.Args())
		return x.Parens(silver.ContPlus(silver.ContPlus(silver.ContCat(x.Text("$PSF.perm_"), x.Text(t.Predname())), x.Render3(t.Pm())), x.Render3(snap)))

	/* Other terms */

	case *First:
		return x.Parens(silver.ContPlus(x.Text("$Snap.first"), x.Render3(t.P())))
	case *Second:
		return x.Parens(silver.ContPlus(x.Text("$Snap.second"), x.Render3(t.P())))

	case *Combine:
		return x.RenderBinaryOp("$Snap.combine", t)

	case *SortWrapper:
		return x.Parens(silver.ContPlus(x.Text(x.Render6(SortWrapperId.Apply(t.T().Sort(), t.To()), true)), x.Render3(t.T())))

	case *Distinct:
		ds := []silver.Cont{}
		for _, s := range t.Symbols().ToSeq() {
			ds = append(ds, x.Text(x.Render6(s.Id(), true)))
		}
		return x.Parens(silver.ContPlus(x.Text("distinct"), x.Ssep(ds, x.Space())))

	case *Let:
		docBindings := []silver.Cont{}
		for _, p := range t.Bindings().Entries() {
			docBindings = append(docBindings, x.Parens(silver.ContPlus(x.Render3(p.F1), x.Render3(p.F2))))
		}
		return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("let"), x.Parens(x.Ssep(docBindings, x.Space()))), x.Render3(t.Body())))

	case *MagicWandSnapshot:
		return x.Render3(t.Mwsf())
	case *MWSFLookup:
		return x.RenderApp("MWSF_apply", []Term{t.Mwsf(), t.Snap()}, Snap)
	case *MagicWandToken:
		return x.RenderApp("MW_token", []Term{t.Mwsf(), t.SnapLhs()}, Bool)

	// The source also lists Quantification here, which the case above has already matched.
	case *MagicWandChunkTerm:
		panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected term %s cannot be translated to SMTLib code", rt.Str(term))))
	}
	panic(rt.NewMatchError(term))
}

func (x *TermToSMTLib2Converter) RenderUnaryOp(op string, t UnaryOp[Term]) silver.Cont {
 x.requireOrdinarySMT()
	return x.Parens(silver.ContCat(x.Text(op), x.Nest(x.defaultIndent, x.Group(silver.ContCat(x.Line2(), x.Render3(t.P()))))))
}

func (x *TermToSMTLib2Converter) RenderUnaryOp2(op string, doc silver.Cont) silver.Cont {
 x.requireOrdinarySMT()
	return x.Parens(silver.ContCat(x.Text(op), x.Nest(x.defaultIndent, x.Group(silver.ContCat(x.Line2(), doc)))))
}

func (x *TermToSMTLib2Converter) RenderBinaryOp(op string, t BinaryOp[Term]) silver.Cont {
 x.requireOrdinarySMT()
	return x.Parens(silver.ContCat(x.Text(op), x.Nest(x.defaultIndent, x.Group(silver.ContCat(silver.ContCat(silver.ContCat(x.Line2(), x.Render3(t.P0())), x.Line2()), x.Render3(t.P1()))))))
}

func (x *TermToSMTLib2Converter) RenderBinaryOp2(op string, left silver.Cont, right silver.Cont) silver.Cont {
 x.requireOrdinarySMT()
	return x.Parens(silver.ContCat(x.Text(op), x.Nest(x.defaultIndent, x.Group(silver.ContCat(silver.ContCat(silver.ContCat(x.Line2(), left), x.Line2()), right)))))
}

func (x *TermToSMTLib2Converter) RenderNAryOp(op string, terms ...Term) silver.Cont {
 x.requireOrdinarySMT()
	ds := []silver.Cont{}
	for _, t := range terms {
		ds = append(ds, x.Render3(t))
	}
	return x.Parens(silver.ContCat(x.Text(op), x.Nest(x.defaultIndent, x.Group(silver.ContCat(x.Line2(), x.Ssep(ds, x.Line2()))))))
}

func (x *TermToSMTLib2Converter) RenderApp(functionName string, args []Term, outSort Sort) silver.Cont {
 x.requireOrdinarySMT()
	ds := []silver.Cont{}
	for _, a := range args {
		ds = append(ds, x.Render3(a))
	}
	docAppNoParens := silver.ContPlus(x.Text(x.sanitize(functionName)), x.Ssep(ds, x.Space()))

	if len(args) > 0 {
		return x.Parens(docAppNoParens)
	}
	return x.Parens(silver.ContPlus(silver.ContPlus(x.Text("as"), docAppNoParens), x.Render(outSort)))
}

func (x *TermToSMTLib2Converter) RenderSMTApp(functionName string, args []Term, outSort Sort) silver.Cont {
 x.requireOrdinarySMT()
	ds := []silver.Cont{}
	for _, a := range args {
		ds = append(ds, x.Render3(a))
	}
	docAppNoParens := silver.ContPlus(x.Text(functionName), x.Ssep(ds, x.Space()))

	if len(args) > 0 {
		return x.Parens(docAppNoParens)
	}
	return docAppNoParens
}

// Render4 renders a quantifier.
func (x *TermToSMTLib2Converter) Render4(q Quantifier) silver.Cont {
 x.requireOrdinarySMT()
	switch q.(type) {
	case *ForallT:
		return x.Text("forall")
	case *ExistsT:
		return x.Text("exists")
	}
	panic(rt.NewMatchError(q))
}

// Render5 renders a literal.
func (x *TermToSMTLib2Converter) Render5(literal Literal) silver.Cont {
 x.requireOrdinarySMT()
	switch l := literal.(type) {
	case *IntLiteral:
		n := l.N()
		if n.Sign() >= 0 {
			return x.Text(n.String())
		}
		return x.Parens(silver.ContPlus(x.Text("- 0"), x.Value(new(big.Int).Neg(n))))
	case *UnitObjT:
		return x.Text("$Snap.unit")
	case *ZeroMaskT:
		return x.Text("$Hp.zeroMask")
	case *PredZeroMaskT:
		return x.Text("$Hp.zeroPredMask")
	case *TrueObjT:
		return x.Text("true")
	case *FalseObjT:
		return x.Text("false")
	case *NullObjT:
		return x.Text("$Ref.null")
	case *SeqNil:
		return x.RenderApp("Seq_empty", []Term{}, literal.Sort())
	case *EmptySet:
		return x.RenderApp("Set_empty", []Term{}, literal.Sort())
	case *EmptyMultiset:
		return x.RenderApp("Multiset_empty", []Term{}, literal.Sort())
	case *EmptyMap:
		return x.RenderApp("Map_empty", []Term{}, literal.Sort())
	}
	panic(rt.NewMatchError(literal))
}

func (x *TermToSMTLib2Converter) RenderAsReal(t Term) silver.Cont {
 x.requireOrdinarySMT()
	if t.Sort() == Int {
		return x.Parens(silver.ContPlus(x.Text("to_real"), x.Render3(t)))
	}
	return x.Render3(t)
}

// Render6 renders an identifier, optionally sanitising the result.
func (x *TermToSMTLib2Converter) Render6(id Identifier, sanitizeIdentifier bool) string {
 if x.sourceSMT!=nil{v,k:=sourceSMTRenderIdentifier(x,id,sanitizeIdentifier);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMT identifier render unavailable"})};return v};if sourceIdentifierMarked(id){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source identifier native SMT renderer held"})}
	var repr string
	switch i := id.(type) {
	case *SimpleIdentifier:
		repr = i.Name()
	case *SuffixedIdentifier:
		repr = x.Render6(i.Prefix(), false) + i.Separator() + i.Suffix()
	case *SortBasedIdentifier:
		args := []any{}
		for _, s := range i.Sorts() {
			args = append(args, x.Convert2(s))
		}
		repr = fmt.Sprintf(i.Template(), args...)
	default:
		panic(rt.NewMatchError(id))
	}

	if sanitizeIdentifier {
		return x.sanitize(repr)
	}
	return repr
}

func (x *TermToSMTLib2Converter) sanitize(str string) string {
 x.requireOrdinarySMT()
	sanitizedName := x.sanitizedNamesCache.GetOrElseUpdate(str, func() string { return x.nameSanitizer.Sanitize(str) })

	return sanitizedName
}

func (x *TermToSMTLib2Converter) Start() {
 if x.sourceSMT!=nil{if !sourceSMTConverterStart(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source TermToSMTLib2Converter lifecycle unavailable"})};return}
	x.sanitizedNamesCache = rt.NewMutMap[string, string]()
}

func (x *TermToSMTLib2Converter) Reset() {
 if x.sourceSMT!=nil{if !sourceSMTConverterReset(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source TermToSMTLib2Converter lifecycle unavailable"})};return}
	x.sanitizedNamesCache.Clear()
}

func (x *TermToSMTLib2Converter) Stop() {
 if x.sourceSMT!=nil{if !sourceSMTConverterStop(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source TermToSMTLib2Converter lifecycle unavailable"})};return}
	if x.sanitizedNamesCache != nil {
		x.sanitizedNamesCache.Clear()
	}
}

// resourceName is the inline match on the resource of SnapToHeap and HeapToSnap.
func resourceName(resource any) string {
	switch r := resource.(type) {
	case *silver.Field:
		return r.Name()
	case *silver.Predicate:
		return r.Name()
	case *MagicWandIdentifier:
		return "$MWSF"
	}
	panic(rt.NewMatchError(resource))
}
