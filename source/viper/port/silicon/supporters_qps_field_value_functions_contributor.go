// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/qps/FieldValueFunctionsContributor.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type FieldValueFunctionsContributor[SO, SY, AX any] interface {
	PreambleContributor[SO, SY, AX]
	Is_FieldValueFunctionsContributor()
}

// DefaultFieldValueFunctionsContributor is class DefaultFieldValueFunctionsContributor(...)
// extends FieldValueFunctionsContributor[sorts.FieldValueFunction, String, String].
type DefaultFieldValueFunctionsContributor struct {
 sourceQP *sourceQPPreambleOwner
	rt.SelfHolder
	preambleReader         PreambleReader[string, string]
	symbolConverter        SymbolConverter
	termConverter          TermConverter[string, string, string]
	config                 *Config
	collectedFields        *InsertionOrderedSet[*silver.Field]
	collectedSorts         *InsertionOrderedSet[*FieldValueFunction]
	collectedFunctionDecls []fvfPreambleBlock
	collectedAxioms        []fvfPreambleBlock
	symbolsAfterAnalysis   []string
	axiomsAfterAnalysis    []string
}

/* PreambleBlock = Comment x Lines */
type fvfPreambleBlock = rt.Tuple2[string, []string]

func NewDefaultFieldValueFunctionsContributor(preambleReader PreambleReader[string, string],
	symbolConverter SymbolConverter,
	termConverter TermConverter[string, string, string],
	config *Config) *DefaultFieldValueFunctionsContributor {
 if r,k:=preambleReader.(*SMTLib2PreambleReader);k&&r.sourcePreamble!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected preamble reader native contributor held"})};if c,k:=termConverter.(*TermToSMTLib2Converter);k&&c.sourceSMT!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected term converter native contributor held"})};if c,k:=symbolConverter.(*DefaultSymbolConverterImpl);k&&c.sourceConverter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected symbol converter native contributor held"})}
	x := &DefaultFieldValueFunctionsContributor{
		preambleReader:  preambleReader,
		symbolConverter: symbolConverter,
		termConverter:   termConverter,
		config:          config,
	}
	x.InitSelf(x)
	x.collectedFields = InsertionOrderedSetObj_Empty[*silver.Field]()
	x.collectedSorts = InsertionOrderedSetObj_Empty[*FieldValueFunction]()
	x.collectedFunctionDecls = []fvfPreambleBlock{}
	x.collectedAxioms = []fvfPreambleBlock{}
	// Vals in Scala, i.e. evaluated here, once, when nothing has been collected yet.
	x.symbolsAfterAnalysis = x.extractPreambleLines(x.collectedFunctionDecls)
	x.axiomsAfterAnalysis = x.extractPreambleLines(x.collectedAxioms)
	return x
}

func (*DefaultFieldValueFunctionsContributor) Is_PreambleContributor()            {}
func (*DefaultFieldValueFunctionsContributor) Is_FieldValueFunctionsContributor() {}

/* Lifetime */

func (x *DefaultFieldValueFunctionsContributor) Reset() {
 if x.sourceQP!=nil{if !sourceQPPreambleReset(x,x.sourceQP){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble reset held"})};return}
	x.collectedFields = InsertionOrderedSetObj_Empty[*silver.Field]()
	x.collectedSorts = InsertionOrderedSetObj_Empty[*FieldValueFunction]()
	x.collectedFunctionDecls = []fvfPreambleBlock{}
	x.collectedAxioms = []fvfPreambleBlock{}
}

func (x *DefaultFieldValueFunctionsContributor) Stop()  {}
func (x *DefaultFieldValueFunctionsContributor) Start() {}

/* Functionality */

func (x *DefaultFieldValueFunctionsContributor) Analyze(program *silver.Program) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	/* TODO: Use viper.silver.ast.utility.QuantifiedPermissions.quantifiedFields instead? */
	silver.Node_Visit(program, func(n silver.Node) (struct{}, bool) {
		if forall, ok := n.(*silver.Forall); ok {
			if m, ok := silver.QuantifiedPermissionAssertion.Unapply(forall).Unpack(); ok {
				if acc, ok := m.F3.(*silver.FieldAccessPredicate); ok {
					x.collectedFields = x.collectedFields.Incl(rt.As[*silver.FieldAccess](acc.Loc()).Field())
					return struct{}{}, true
				}
			}
			x.addTriggerFields(forall.Triggers())
			return struct{}{}, true
		}
		if exists, ok := n.(*silver.Exists); ok {
			x.addTriggerFields(exists.Triggers())
			return struct{}{}, true
		}
		return struct{}{}, false
	})

	// WARNING: DefaultSetsContributor contributes a sort that is due to QPs over fields

	x.collectedSorts = InsertionOrderedSetObj_Apply4(rt.Map1(x.collectedFields.Iterator(), func(f *silver.Field) *FieldValueFunction {
		return NewFieldValueFunction(x.symbolConverter.ToSort(f.Typ()), f.Name())
	}))

	x.collectedFunctionDecls = x.GenerateFunctionDecls()
	x.collectedAxioms = x.GenerateAxioms()
}

// addTriggerFields is the second/third case of the visit in analyze
// (collects FieldAccess nodes nested in the trigger expressions).
func (x *DefaultFieldValueFunctionsContributor) addTriggerFields(triggers []*silver.Trigger) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, tr := range triggers {
		for _, e := range tr.Exps() {
			collected := silver.Node_DeepCollect(e, rt.PF[silver.Node, *silver.FieldAccess](func(n silver.Node) (*silver.FieldAccess, bool) {
				fa, ok := n.(*silver.FieldAccess)
				return fa, ok
			}))
			for _, fa := range collected {
				x.collectedFields = x.collectedFields.Incl(fa.Field())
			}
		}
	}
}

func (x *DefaultFieldValueFunctionsContributor) extractPreambleLines(from ...[]fvfPreambleBlock) []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	out := []string{}
	for _, blocks := range from {
		for _, b := range blocks {
			out = rt.Concat(out, b.F2)
		}
	}
	return out
}

func (x *DefaultFieldValueFunctionsContributor) emitPreambleLines(sink ProverLike, from ...[]fvfPreambleBlock) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, blocks := range from {
		for _, b := range blocks {
			comment := b.F1
			declarations := b.F2
			sink.Comment(func() string { return comment })
			sink.Emit2(declarations)
		}
	}
}

func (x *DefaultFieldValueFunctionsContributor) GenerateFunctionDecls() []fvfPreambleBlock { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	templateFile := "/field_value_functions_declarations.smt2"

	var out []fvfPreambleBlock
	for _, f := range x.collectedFields.Iterator() {
		sort_ := x.symbolConverter.ToSort(f.Typ())
		id := f.Name()
		substitutions := rt.MapOf(
			rt.T2("$FLD$", id),
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
			rt.T2("$T$", x.termConverter.ConvertSanitized(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(templateFile, substitutions)

		out = append(out, rt.T2[string, []string](fmt.Sprintf("%s [%s: %s]", templateFile, id, rt.Str(sort_)), declarations))
	}
	return out
}

func (x *DefaultFieldValueFunctionsContributor) GenerateAxioms() []fvfPreambleBlock { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	templateFile := "/field_value_functions_axioms.smt2"
	if x.config.DisableISCTriggers().Apply() {
		templateFile = "/field_value_functions_axioms_no_triggers.smt2"
	}

	var out []fvfPreambleBlock
	for _, f := range x.collectedFields.Iterator() {
		sort_ := x.symbolConverter.ToSort(f.Typ())
		id := f.Name()
		substitutions := rt.MapOf(
			rt.T2("$FLD$", id),
			rt.T2("$S$", x.termConverter.Convert2(sort_)),
			rt.T2("$T$", x.termConverter.ConvertSanitized(sort_)),
		)
		declarations := x.preambleReader.ReadParametricPreamble(templateFile, substitutions)

		out = append(out, rt.T2[string, []string](fmt.Sprintf("%s [%s: %s]", templateFile, id, rt.Str(sort_)), declarations))
	}
	return out
}

func (x *DefaultFieldValueFunctionsContributor) SortsAfterAnalysis() []*FieldValueFunction { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.collectedSorts.Iterator()
}

func (x *DefaultFieldValueFunctionsContributor) DeclareSortsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	for _, s := range x.SortsAfterAnalysis() {
		sink.Declare(SortDeclObj.Apply(s))
	}
}

func (x *DefaultFieldValueFunctionsContributor) SymbolsAfterAnalysis() []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.symbolsAfterAnalysis
}

func (x *DefaultFieldValueFunctionsContributor) DeclareSymbolsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	x.emitPreambleLines(sink, x.collectedFunctionDecls)
}

func (x *DefaultFieldValueFunctionsContributor) AxiomsAfterAnalysis() []string { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	return x.axiomsAfterAnalysis
}

func (x *DefaultFieldValueFunctionsContributor) EmitAxiomsAfterAnalysis(sink ProverLike) { if x.sourceQP!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QP preamble native entry held"})};
	x.emitPreambleLines(sink, x.collectedAxioms)
}

func (x *DefaultFieldValueFunctionsContributor) UpdateGlobalStateAfterAnalysis() { /* Nothing to contribute*/
}
