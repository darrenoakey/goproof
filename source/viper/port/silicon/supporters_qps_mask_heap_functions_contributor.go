// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silicon src/main/scala/supporters/qps/MaskHeapFunctionsContributor.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// MaskHeapFunctionsContributor is class MaskHeapFunctionsContributor(preambleReader, symbolConverter,
// termConverter, config) extends PreambleContributor[Sort, String, String].
type MaskHeapFunctionsContributor struct {
 sourceQP *sourceQPPreambleOwner
	rt.SelfHolder
	preambleReader         PreambleReader[string, string]
	symbolConverter        SymbolConverter
	termConverter          TermConverter[string, string, string]
	config                 *Config
	wandHeapsRequired      bool
	collectedFields        *InsertionOrderedSet[*silver.Field]
	collectedPredicates    *InsertionOrderedSet[*silver.Predicate]
	collectedSorts         *InsertionOrderedSet[HeapSort]
	predicateSorts         *InsertionOrderedSet[Sort]
	collectedFunctionDecls []mhPreambleBlock
	collectedAxioms        []mhPreambleBlock
	symbolsAfterAnalysis   []string
	axiomsAfterAnalysis    []string
}

/* PreambleBlock = Comment x Lines */
type mhPreambleBlock = rt.Tuple2[string, []string]

func NewMaskHeapFunctionsContributor(preambleReader PreambleReader[string, string],
	symbolConverter SymbolConverter,
	termConverter TermConverter[string, string, string],
	config *Config) *MaskHeapFunctionsContributor {
 if r,k:=preambleReader.(*SMTLib2PreambleReader);k&&r.sourcePreamble!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected preamble reader native contributor held"})};if c,k:=termConverter.(*TermToSMTLib2Converter);k&&c.sourceSMT!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected term converter native contributor held"})};if c,k:=symbolConverter.(*DefaultSymbolConverterImpl);k&&c.sourceConverter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected symbol converter native contributor held"})}
	x := &MaskHeapFunctionsContributor{
		preambleReader:  preambleReader,
		symbolConverter: symbolConverter,
		termConverter:   termConverter,
		config:          config,
	}
	x.InitSelf(x)
	x.collectedFields = InsertionOrderedSetObj_Empty[*silver.Field]()
	x.collectedPredicates = InsertionOrderedSetObj_Empty[*silver.Predicate]()
	x.collectedSorts = InsertionOrderedSetObj_Empty[HeapSort]()
	x.predicateSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctionDecls = []mhPreambleBlock{}
	x.collectedAxioms = []mhPreambleBlock{}
	// Vals in Scala, i.e. evaluated here, once, when nothing has been collected yet.
	x.symbolsAfterAnalysis = x.extractPreambleLines(x.collectedFunctionDecls)
	x.axiomsAfterAnalysis = x.extractPreambleLines(x.collectedAxioms)
	return x
}

func (*MaskHeapFunctionsContributor) Is_PreambleContributor() {}

/* Lifetime */

func (x *MaskHeapFunctionsContributor) Reset() {
 if x.sourceQP!=nil{if !sourceQPPreambleReset(x,x.sourceQP){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble reset held"})};return}
	x.collectedFields = InsertionOrderedSetObj_Empty[*silver.Field]()
	x.collectedPredicates = InsertionOrderedSetObj_Empty[*silver.Predicate]()
	x.collectedSorts = InsertionOrderedSetObj_Empty[HeapSort]()
	x.predicateSorts = InsertionOrderedSetObj_Empty[Sort]()
	x.collectedFunctionDecls = []mhPreambleBlock{}
	x.collectedAxioms = []mhPreambleBlock{}
	x.wandHeapsRequired = false
}

func (x *MaskHeapFunctionsContributor) Stop()  {}
func (x *MaskHeapFunctionsContributor) Start() {}

/* Functionality */

func (x *MaskHeapFunctionsContributor) Analyze(program *silver.Program) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	if VerifierObj.Config().MaskHeapMode().Apply() {
		for _, f := range program.Fields() {
			x.collectedFields = x.collectedFields.Incl(f)
		}
		for _, p := range program.Predicates() {
			x.collectedPredicates = x.collectedPredicates.Incl(p)
		}

		// WARNING: DefaultSetsContributor contributes a sort that is due to QPs over fields

		x.collectedSorts = InsertionOrderedSetObj_Apply4(rt.Map1(x.collectedFields.Iterator(), func(f *silver.Field) HeapSort {
			return NewHeapSort(x.symbolConverter.ToSort(f.Typ()))
		})).Incl(MaskSort)
		x.predicateSorts = InsertionOrderedSetObj_Apply4[Sort]([]Sort{PredHeapSort, PredMaskSort})

		if silver.Node_ExistsDefined[struct{}](program, func(n silver.Node) (struct{}, bool) {
			_, ok := n.(*silver.MagicWand)
			return struct{}{}, ok
		}) {
			x.wandHeapsRequired = true
			x.predicateSorts = x.predicateSorts.Incl(WandHeapSort)
		}

		x.collectedFunctionDecls = x.GenerateFunctionDecls()
		x.collectedAxioms = x.GenerateAxioms()
	}
}

func (x *MaskHeapFunctionsContributor) extractPreambleLines(from ...[]mhPreambleBlock) []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	out := []string{}
	for _, blocks := range from {
		for _, b := range blocks {
			out = rt.Concat(out, b.F2)
		}
	}
	return out
}

func (x *MaskHeapFunctionsContributor) emitPreambleLines(sink ProverLike, from ...[]mhPreambleBlock) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, blocks := range from {
		for _, b := range blocks {
			comment := b.F1
			declarations := b.F2
			sink.Comment(func() string { return comment })
			sink.Emit2(declarations)
		}
	}
}

func (x *MaskHeapFunctionsContributor) GenerateFunctionDecls() []mhPreambleBlock { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	// maps
	mapsFile := "/maps_functions.smt2"
	var mapsResults []mhPreambleBlock
	for _, heapSort := range x.collectedSorts.Iterator() {
		sort_ := heapSort.ValueSort()
		substitutions := rt.MapOf(
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
			rt.T2("$T$", x.termConverter.ConvertSanitized(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(mapsFile, substitutions)

		mapsResults = append(mapsResults, rt.T2[string, []string](fmt.Sprintf("%s [sort: %s]", mapsFile, rt.Str(sort_)), declarations))
	}

	// zeroMask
	maskFile := "/mask_functions.smt2"
	maskDeclarations := x.preambleReader.ReadParametricPreamble(maskFile, rt.EmptyMap[string, string]())
	maskResult := rt.T2[string, []string](maskFile, maskDeclarations)

	predResults := []mhPreambleBlock{}
	if !x.collectedPredicates.IsEmpty() || x.wandHeapsRequired {
		// map Pred (snap to snap)
		substitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$S$", x.termConverter.Convert2(Snap)),
			rt.T2("$T$", "$Pred"),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(mapsFile, substitutions)

		// map PredMask (snap to perm)
		predMapsSubstitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$S$", x.termConverter.Convert2(Perm)),
			rt.T2("$T$", "$PredMask"),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		predMapsDeclarations := x.preambleReader.ReadParametricPreamble(mapsFile, predMapsSubstitutions)

		predMapsResult := []mhPreambleBlock{
			rt.T2[string, []string](fmt.Sprintf("%s [Pred]", mapsFile), declarations),
			rt.T2[string, []string](fmt.Sprintf("%s [PredMask]", mapsFile), predMapsDeclarations),
		}
		if x.wandHeapsRequired {
			// map MWSF (snap to MWSF)
			wandSubstitutions := rt.MapOf(
				rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
				rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
				rt.T2("$S$", x.termConverter.Convert2(MagicWandSnapFunction)),
				rt.T2("$T$", "$MWSF"),
				rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
			)
			wandDeclarations := x.preambleReader.ReadParametricPreamble(mapsFile, wandSubstitutions)
			predMapsResult = append(predMapsResult, rt.T2[string, []string](fmt.Sprintf("%s [MWSF]", mapsFile), wandDeclarations))
		}

		predMaskDeclarations := x.preambleReader.ReadParametricPreamble(maskFile, rt.MapOf(
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
			rt.T2(x.termConverter.Convert2(Perm), "$PredMask"),
			rt.T2("zeroMask", "zeroPredMask"),
		))
		predMaskResult := rt.T2[string, []string](maskFile, predMaskDeclarations)
		predResults = append(predMapsResult, predMaskResult)
	}

	// wrappers
	wrapperFile := "/heapwrappers_functions.smt2"
	var wrapperResults []mhPreambleBlock
	for _, resource := range x.collectedFields.Iterator() {
		sort_ := x.symbolConverter.ToSort(resource.Typ())
		id := resource.Name()
		substitutions := rt.MapOf(
			rt.T2("$FLD$", id),
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
			rt.T2("$T$", x.termConverter.ConvertSanitized(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(wrapperFile, substitutions)

		wrapperResults = append(wrapperResults, rt.T2[string, []string](fmt.Sprintf("%s [id: %s, sort: %s]", wrapperFile, id, rt.Str(sort_)), declarations))
	}
	var predWrapperResults []mhPreambleBlock
	for _, pred := range x.collectedPredicates.Iterator() {
		substitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$T$", "$Pred"),
			rt.T2("$FLD$", pred.Name()),
			rt.T2("$S$", x.termConverter.Convert2(Snap)),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(wrapperFile, substitutions)

		// Upstream string: s"$wrapperFile [predicate: $pred.name,]", which interpolates pred, not pred.name
		predWrapperResults = append(predWrapperResults, rt.T2[string, []string](
			fmt.Sprintf("%s [predicate: %s.name,]", wrapperFile, rt.Str(pred)), declarations))
	}

	result := rt.Concat(mapsResults, []mhPreambleBlock{maskResult}, predResults, wrapperResults, predWrapperResults)

	if x.wandHeapsRequired {
		substitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$MWSF"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$T$", "$MWSF"),
			rt.T2("$FLD$", "$MWSF"),
			rt.T2("$S$", x.termConverter.Convert2(MagicWandSnapFunction)),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(wrapperFile, substitutions)

		result = append(result, rt.T2[string, []string](fmt.Sprintf("%s [wands,]", wrapperFile), declarations))
	}
	return result
}

func (x *MaskHeapFunctionsContributor) GenerateAxioms() []mhPreambleBlock { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	// maps
	mapsFile := "/maps_axioms.smt2"
	var mapsResults []mhPreambleBlock
	for _, heapSort := range x.collectedSorts.Iterator() {
		sort_ := heapSort.ValueSort()
		substitutions := rt.MapOf(
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
			rt.T2("$T$", x.termConverter.ConvertSanitized(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(mapsFile, substitutions)

		mapsResults = append(mapsResults, rt.T2[string, []string](fmt.Sprintf("%s [sort: %s]", mapsFile, rt.Str(sort_)), declarations))
	}

	// zeroMask
	maskFile := "/mask_axioms.smt2"
	maskDeclarations := x.preambleReader.ReadParametricPreamble(maskFile, rt.EmptyMap[string, string]())
	maskResult := rt.T2[string, []string](maskFile, maskDeclarations)

	predResults := []mhPreambleBlock{}
	if !x.collectedPredicates.IsEmpty() || x.wandHeapsRequired {
		// map Pred (snap to snap)
		substitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$S$", x.termConverter.Convert2(Snap)),
			rt.T2("$T$", "$Pred"),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(mapsFile, substitutions)

		// map PredMask (snap to perm)
		predMapsSubstitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$S$", x.termConverter.Convert2(Perm)),
			rt.T2("$T$", "$PredMask"),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		predMapsDeclarations := x.preambleReader.ReadParametricPreamble(mapsFile, predMapsSubstitutions)

		predMapsResult := []mhPreambleBlock{
			rt.T2[string, []string](fmt.Sprintf("%s [Pred]", mapsFile), declarations),
			rt.T2[string, []string](fmt.Sprintf("%s [PredMask]", mapsFile), predMapsDeclarations),
		}
		if x.wandHeapsRequired {
			// map MWSF (snap to MWSF)
			wandSubstitutions := rt.MapOf(
				rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
				rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
				rt.T2("$S$", x.termConverter.Convert2(MagicWandSnapFunction)),
				rt.T2("$T$", "$MWSF"),
				rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
			)
			wandDeclarations := x.preambleReader.ReadParametricPreamble(mapsFile, wandSubstitutions)
			predMapsResult = append(predMapsResult, rt.T2[string, []string](fmt.Sprintf("%s [MWSF]", mapsFile), wandDeclarations))
		}

		predMaskDeclarations := x.preambleReader.ReadParametricPreamble(maskFile, rt.MapOf(
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
			rt.T2(x.termConverter.Convert2(Perm), "$PredMask"),
			rt.T2("zeroMask", "zeroPredMask"),
		))
		predMaskResult := rt.T2[string, []string](maskFile, predMaskDeclarations)
		predResults = append(predMapsResult, predMaskResult)
	}

	// wrappers
	wrapperFile := "/heapwrappers_axioms.smt2"
	var wrapperResults []mhPreambleBlock
	for _, resource := range x.collectedFields.Iterator() {
		sort_ := x.symbolConverter.ToSort(resource.Typ())
		id := resource.Name()
		substitutions := rt.MapOf(
			rt.T2("$FLD$", id),
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
			rt.T2("$T$", x.termConverter.ConvertSanitized(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(wrapperFile, substitutions)

		wrapperResults = append(wrapperResults, rt.T2[string, []string](fmt.Sprintf("%s [id: %s, sort: %s]", wrapperFile, id, rt.Str(sort_)), declarations))
	}
	var predWrapperResults []mhPreambleBlock
	for _, pred := range x.collectedPredicates.Iterator() {
		substitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$T$", "$Pred"),
			rt.T2("$FLD$", pred.Name()),
			rt.T2("$S$", x.termConverter.Convert2(Snap)),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(wrapperFile, substitutions)

		// Upstream string: s"$wrapperFile [predicate: $pred.name,]", which interpolates pred, not pred.name
		predWrapperResults = append(predWrapperResults, rt.T2[string, []string](
			fmt.Sprintf("%s [predicate: %s.name,]", wrapperFile, rt.Str(pred)), declarations))
	}

	result := rt.Concat(mapsResults, []mhPreambleBlock{maskResult}, predResults, wrapperResults, predWrapperResults)

	if x.wandHeapsRequired {
		substitutions := rt.MapOf(
			rt.T2("$Hp.get_$Perm", "$Hp.get_$PredMask"),
			rt.T2("$Hp<$Perm>", "$Hp<$PredMask>"),
			rt.T2("$T$", "$MWSF"),
			rt.T2("$FLD$", "$MWSF"),
			rt.T2("$S$", x.termConverter.Convert2(MagicWandSnapFunction)),
			rt.T2(x.termConverter.Convert2(Ref), x.termConverter.Convert2(Snap)),
		)
		wandWrapperDeclarations := x.preambleReader.ReadParametricPreamble(wrapperFile, substitutions)
		result = append(result, rt.T2[string, []string](fmt.Sprintf("%s [wands,]", wrapperFile), wandWrapperDeclarations))
	}
	return result
}

func (x *MaskHeapFunctionsContributor) SortsAfterAnalysis() []Sort { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return insertionOrderedSetPlusPlus(InsertionOrderedSetObj_Apply4(rt.Up[Sort](x.collectedSorts.Iterator())), x.predicateSorts).Iterator()
}

func (x *MaskHeapFunctionsContributor) DeclareSortsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, s := range x.SortsAfterAnalysis() {
		sink.Declare(SortDeclObj.Apply(s))
	}
}

func (x *MaskHeapFunctionsContributor) SymbolsAfterAnalysis() []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.symbolsAfterAnalysis
}

func (x *MaskHeapFunctionsContributor) DeclareSymbolsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	x.emitPreambleLines(sink, x.collectedFunctionDecls)
}

func (x *MaskHeapFunctionsContributor) AxiomsAfterAnalysis() []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.axiomsAfterAnalysis
}

func (x *MaskHeapFunctionsContributor) EmitAxiomsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	x.emitPreambleLines(sink, x.collectedAxioms)
}

func (x *MaskHeapFunctionsContributor) UpdateGlobalStateAfterAnalysis() { /* Nothing to contribute*/ }
