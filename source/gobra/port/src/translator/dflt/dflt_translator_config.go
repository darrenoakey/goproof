// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/context/DfltTranslatorConfig.scala.
//
// Provisional dependencies (unported, not yet present under port/src; import paths
// agreed with the integration owner conv-23c4e6eb4a1fdd63):
//   - gobra-direct/ast/ast_internal                      (Scala GlobalVarDecl, in.Method, in.Function,
//                                                     in.PureMethod, in.PureFunction, in.MPredicate, in.FPredicate)
//   - gobra-direct/frontend                          (Scala viper.gobra.frontend.Config)
//   - gobra-direct/translator/encodings              (Scala encodings: Bool, Int, Permission, Pointer,
//                                                     Struct, Closure, Interface, Sequence, Set, Option,
//                                                     Domain, Adt, Slice, Pred, Channel, String, Map,
//                                                     MathematicalMap, Float, Assertion, Call, Memory,
//                                                     Control, Termination, BuiltIn, Outline, Critical,
//                                                     Defer, Global, Comments)
//   - gobra-direct/translator/encodings/adts|arrays|channels|closures|defaults|interfaces|maps|options|preds|sequences|sets|slices|structs
//   - gobra-direct/translator/encodings/combinators  (Scala DefaultEncoding, FinalTypeEncoding,
//                                                     SafeTypeEncodingCombiner, TypeEncoding)
//   - gobra-direct/translator/library/*              (arrays, conditions, equality, fields, fixpoints,
//                                                     multiplicity, options, slices, tos, tuples, unknowns)
//   - gobra-direct/translator/util                   (Scala ViperWriter.MemberWriter)
//   - gobra-direct/viper/silver/ast                  (Scala viper.silver.ast, `vpr`)
//
// Interface assumptions: the Scala class uses default constructor arguments. Go has no
// default arguments, so NewDfltTranslatorConfig fills every nil component with the same
// default implementation Scala would construct. The anonymous DefaultEncoding is a
// struct implementing combinators.DefaultEncoding by delegating to the default encodings.
package dflt

import (
	"reflect"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend"
	"gobra-direct/translator/encodings"
	"gobra-direct/translator/encodings/adts"
	"gobra-direct/translator/encodings/arrays"
	"gobra-direct/translator/encodings/channels"
	"gobra-direct/translator/encodings/closures"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/encodings/defaults"
	"gobra-direct/translator/encodings/interfaces"
	"gobra-direct/translator/encodings/maps"
	"gobra-direct/translator/encodings/options"
	"gobra-direct/translator/encodings/preds"
	"gobra-direct/translator/encodings/sequences"
	"gobra-direct/translator/encodings/sets"
	"gobra-direct/translator/encodings/slices"
	"gobra-direct/translator/encodings/structs"
	"gobra-direct/translator/encodings/typeless"
	libArrays "gobra-direct/translator/library/arrays"
	"gobra-direct/translator/library/conditions"
	"gobra-direct/translator/library/equality"
	"gobra-direct/translator/library/fields"
	"gobra-direct/translator/library/fixpoints"
	"gobra-direct/translator/library/multiplicity"
	libOptions "gobra-direct/translator/library/options"
	libSlices "gobra-direct/translator/library/slices"
	"gobra-direct/translator/library/tos"
	"gobra-direct/translator/library/tuples"
	"gobra-direct/translator/library/unknowns"
	"gobra-direct/translator/util"
	vpr "gobra-direct/viper/silver"
)

// DfltTranslatorConfigComponents carries the optional components of the Scala constructor.
// A nil field selects the default implementation, as the Scala default arguments do.
type DfltTranslatorConfigComponents struct {
	Field          fields.Fields
	Array          libArrays.Arrays
	SeqToSet       tos.SeqToSet
	SeqMultiplicity multiplicity.SeqMultiplicity
	Option         libOptions.Options
	Fixpoint       fixpoints.Fixpoint
	Tuple          tuples.Tuples
	Equality       equality.Equality
	Condition      conditions.Conditions
	UnknownValue   unknowns.UnknownValues
}

// DfltTranslatorConfig mirrors class viper.gobra.translator.context.DfltTranslatorConfig.
type DfltTranslatorConfig struct {
	field           fields.Fields
	array           libArrays.Arrays
	seqToSet        tos.SeqToSet
	seqMultiplicity multiplicity.SeqMultiplicity
	option          libOptions.Options
	fixpoint        fixpoints.Fixpoint
	tuple           tuples.Tuples
	equality        equality.Equality
	condition       conditions.Conditions
	unknownValue    unknowns.UnknownValues

	seqToMultiset tos.SeqToMultiset
	optionToSeq   tos.OptionToSeq
	slice         libSlices.Slices

	arrayEncoding   *arrays.ArrayEncoding
	methodEncoding  *defaults.DefaultMethodEncoding
	pureMethodEnc   *defaults.DefaultPureMethodEncoding
	predicateEnc    *defaults.DefaultPredicateEncoding
	globalVarEnc    *defaults.DefaultGlobalVarEncoding
	triggerExprEnc  *defaults.DefaultTriggerExprEncoding

	typeEncoding    combinators.TypeEncoding
	defaultEncoding combinators.DefaultEncoding

	config *frontend.Config
}

// NewDfltTranslatorConfig mirrors the Scala constructor, including its initialization order.
func NewDfltTranslatorConfig(c DfltTranslatorConfigComponents, config *frontend.Config) *DfltTranslatorConfig {
    return newDfltTranslatorConfig(c,config,false)
}

// Actual default constructor used only by the dormant selected Translator.
// No caller-provided component overrides in this source-root mode.
func NewScopedSourceDfltTranslatorConfig(config *frontend.Config)*DfltTranslatorConfig{
    return newDfltTranslatorConfig(DfltTranslatorConfigComponents{},config,true)
}

func newDfltTranslatorConfig(c DfltTranslatorConfigComponents,config *frontend.Config,sourceMode bool)*DfltTranslatorConfig{
	d := &DfltTranslatorConfig{config: config}
    // First default argument in the pinned source constructor.
    if sourceMode{d.field=fields.NewScopedSourceFieldsImpl()}else{
	    d.field = orDefault[fields.Fields](c.Field, func() fields.Fields { return fields.NewFieldsImpl() })
    }
	if sourceMode{d.array=libArrays.NewScopedSourceArraysImpl()}else{d.array = orDefault[libArrays.Arrays](c.Array, func() libArrays.Arrays { return libArrays.NewArraysImpl() })}
	if sourceMode{d.seqToSet=tos.NewScopedSourceSeqToSetImpl()}else{d.seqToSet = orDefault[tos.SeqToSet](c.SeqToSet, func() tos.SeqToSet { return tos.NewSeqToSetImpl() })}
	if sourceMode{d.seqMultiplicity=multiplicity.NewScopedSourceSeqMultiplicityImpl()}else{d.seqMultiplicity = orDefault[multiplicity.SeqMultiplicity](c.SeqMultiplicity, func() multiplicity.SeqMultiplicity { return multiplicity.NewSeqMultiplicityImpl() })}
	if sourceMode{d.option=libOptions.NewScopedSourceOptionImpl()}else{d.option = orDefault[libOptions.Options](c.Option, func() libOptions.Options { return libOptions.NewOptionImpl() })}
	d.fixpoint = orDefault[fixpoints.Fixpoint](c.Fixpoint, func() fixpoints.Fixpoint { return fixpoints.NewFixpointImpl() })
	if sourceMode{d.tuple=tuples.NewScopedSourceTuplesImpl()}else{d.tuple = orDefault[tuples.Tuples](c.Tuple, func() tuples.Tuples { return tuples.NewTuplesImpl() })}
	if sourceMode{d.equality=equality.NewScopedSourceEqualityImpl()}else{d.equality = orDefault[equality.Equality](c.Equality, func() equality.Equality { return equality.NewEqualityImpl() })}
    // Ninth default constructor component: do not allocate before the
    // seven intervening actual default components.
    if sourceMode{d.condition=conditions.NewScopedSourceConditionsImpl()}else{
	    d.condition = orDefault[conditions.Conditions](c.Condition, func() conditions.Conditions { return conditions.NewConditionsImpl() })
    }
	if sourceMode{d.unknownValue=unknowns.NewScopedSourceUnknownValuesImpl()}else{d.unknownValue = orDefault[unknowns.UnknownValues](c.UnknownValue, func() unknowns.UnknownValues { return unknowns.NewUnknownValuesImpl() })}

	if sourceMode{d.seqToMultiset=tos.NewScopedSourceSeqToMultisetImpl(d.seqMultiplicity)}else{d.seqToMultiset = tos.NewSeqToMultisetImpl(d.seqMultiplicity)}
	if sourceMode{d.optionToSeq=tos.NewScopedSourceOptionToSeqImpl(d.option)}else{d.optionToSeq = tos.NewOptionToSeqImpl(d.option)}
	if sourceMode{d.slice=libSlices.NewScopedSourceSlicesImpl(d.array)}else{d.slice = libSlices.NewSlicesImpl(d.array)}

    // Actual source body val arrayEncoding (after the three dependent
    // library components). The earlier second default argument is the
    // different Arrays library owner and remains unchanged.
    if sourceMode{d.arrayEncoding=arrays.NewScopedSourceArrayEncoding()}else{
	    d.arrayEncoding = arrays.NewArrayEncoding()
    }

	d.methodEncoding = defaults.NewDefaultMethodEncoding()
	d.pureMethodEnc = defaults.NewDefaultPureMethodEncoding()
    if sourceMode{d.predicateEnc=defaults.NewScopedSourceDefaultPredicateEncoding()}else{
	d.predicateEnc = defaults.NewDefaultPredicateEncoding()
    }
	d.globalVarEnc = defaults.NewDefaultGlobalVarEncoding()
	d.triggerExprEnc = defaults.NewDefaultTriggerExprEncoding()

    // The actual outer FinalTypeEncoding is allocated after the
    // original SafeTypeEncodingCombiner and ordered vector.
    finalEncodingCtor:=combinators.NewFinalTypeEncoding
    if sourceMode{finalEncodingCtor=combinators.NewScopedSourceFinalTypeEncoding}
	d.typeEncoding = finalEncodingCtor(
		combinators.NewSafeTypeEncodingCombiner([]combinators.TypeEncoding{
			encodings.NewBoolEncoding(), func()*encodings.IntEncoding{
                // Original second type-encoding vector element.
                if sourceMode{return encodings.NewScopedSourceIntEncoding()}
                return encodings.NewIntEncoding()
            }(), encodings.NewPermissionEncoding(),
			encodings.NewPointerEncoding(), func()*structs.StructEncoding{
                if sourceMode{return structs.NewScopedSourceStructEncoding()}
                return structs.NewStructEncoding()
            }(), d.arrayEncoding, func()*closures.ClosureEncoding{
                // Original vector slot after the retained ArrayEncoding.
                if sourceMode{return closures.NewScopedSourceClosureEncoding()}
                return closures.NewClosureEncoding()
            }(), interfaces.NewInterfaceEncoding(),
			func()*sequences.SequenceEncoding{
                if sourceMode{return sequences.NewScopedSourceSequenceEncoding()}
                return sequences.NewSequenceEncoding()
            }(), sets.NewSetEncoding(), options.NewOptionEncoding(), encodings.NewDomainEncoding(), func()*adts.AdtEncoding{
                // Exact original slot after DomainEncoding and before SliceEncoding.
                if sourceMode{return adts.NewScopedSourceAdtEncoding()}
                return adts.NewAdtEncoding()
            }(),
			func()*slices.SliceEncoding{
                // Actual vector element: after AdtEncoding, before PredEncoding.
                // Retain the already constructed ArrayEncoding owner.
                if sourceMode{return slices.NewScopedSourceSliceEncoding(d.arrayEncoding)}
                return slices.NewSliceEncoding(d.arrayEncoding)
            }(), func()*preds.PredEncoding{
                // Original type-encoding vector element after SliceEncoding.
                if sourceMode{return preds.NewScopedSourcePredEncoding()}
                return preds.NewPredEncoding()
            }(), func()*channels.ChannelEncoding{
                // Exact original channel slot after PredEncoding, before StringEncoding.
                if sourceMode{return channels.NewScopedSourceChannelEncoding()}
                return channels.NewChannelEncoding()
            }(), func()*encodings.StringEncoding{
                if sourceMode{return encodings.NewScopedSourceStringEncoding()}
                return encodings.NewStringEncoding()
            }(),
			func()*maps.MapEncoding{
                // Original MapEncoding after StringEncoding, before MathematicalMap.
                if sourceMode{return maps.NewScopedSourceMapEncoding()}
                return maps.NewMapEncoding()
            }(), maps.NewMathematicalMapEncoding(), encodings.NewFloatEncoding(),
			func()*typeless.AssertionEncoding{
                // Exact original slot after FloatEncoding and before CallEncoding.
                if sourceMode{return typeless.NewScopedSourceAssertionEncoding(config)}
                return typeless.NewAssertionEncoding(config)
            }(), func()*typeless.CallEncoding{
                // Actual original vector slot after AssertionEncoding before MemoryEncoding.
                if sourceMode{return typeless.NewScopedSourceCallEncoding()}
                return typeless.NewCallEncoding()
            }(), typeless.NewMemoryEncoding(), func()*typeless.ControlEncoding{
                // Original ControlEncoding slot after MemoryEncoding.
                if sourceMode{return typeless.NewScopedSourceControlEncoding()}
                return typeless.NewControlEncoding()
            }(),
			func()*typeless.TerminationEncoding{
                // Original TerminationEncoding slot after ControlEncoding.
                if sourceMode{return typeless.NewScopedSourceTerminationEncoding()}
                return typeless.NewTerminationEncoding()
            }(), typeless.NewBuiltInEncoding(), func()*typeless.OutlineEncoding{
                // Original OutlineEncoding slot after BuiltInEncoding.
                if sourceMode{return typeless.NewScopedSourceOutlineEncoding()}
                return typeless.NewOutlineEncoding()
            }(), typeless.NewCriticalEncoding(), func()*typeless.DeferEncoding{
                // Original DeferEncoding slot after CriticalEncoding.
                if sourceMode{return typeless.NewScopedSourceDeferEncoding()}
                return typeless.NewDeferEncoding()
            }(),
			typeless.NewGlobalEncoding(), typeless.NewComments(),
		}, []combinators.TypeEncoding{
			d.methodEncoding, d.pureMethodEnc, d.predicateEnc, d.globalVarEnc, d.triggerExprEnc,
		}),
	)

	d.defaultEncoding = &dfltDefaultEncoding{d: d}
	return d
}

// orDefault returns the supplied component, or constructs the default when it is nil.
func orDefault[T any](supplied T, build func() T) T {
	if isNilValue(supplied) {
		return build()
	}
	return supplied
}

// isNilValue reports whether an interface-typed component was left unset.
func isNilValue(v any) bool {
	if v == nil {
		return true
	}
	rv := reflect.ValueOf(v)
	switch rv.Kind() {
	case reflect.Ptr, reflect.Map, reflect.Slice, reflect.Interface, reflect.Func, reflect.Chan:
		return rv.IsNil()
	}
	return false
}

// Field returns the field component.
func (d *DfltTranslatorConfig) Field() fields.Fields { return d.field }

// Array returns the array component.
func (d *DfltTranslatorConfig) Array() libArrays.Arrays { return d.array }

// SeqToSet returns the sequence-to-set component.
func (d *DfltTranslatorConfig) SeqToSet() tos.SeqToSet { return d.seqToSet }

// SeqToMultiset returns the sequence-to-multiset component.
func (d *DfltTranslatorConfig) SeqToMultiset() tos.SeqToMultiset { return d.seqToMultiset }

// SeqMultiplicity returns the sequence multiplicity component.
func (d *DfltTranslatorConfig) SeqMultiplicity() multiplicity.SeqMultiplicity { return d.seqMultiplicity }

// Option returns the option component.
func (d *DfltTranslatorConfig) Option() libOptions.Options { return d.option }

// OptionToSeq returns the option-to-sequence component.
func (d *DfltTranslatorConfig) OptionToSeq() tos.OptionToSeq { return d.optionToSeq }

// Slice returns the slice component.
func (d *DfltTranslatorConfig) Slice() libSlices.Slices { return d.slice }

// Fixpoint returns the fixpoint component.
func (d *DfltTranslatorConfig) Fixpoint() fixpoints.Fixpoint { return d.fixpoint }

// Tuple returns the tuple component.
func (d *DfltTranslatorConfig) Tuple() tuples.Tuples { return d.tuple }

// Equality returns the equality component.
func (d *DfltTranslatorConfig) Equality() equality.Equality { return d.equality }

// Condition returns the condition component.
func (d *DfltTranslatorConfig) Condition() conditions.Conditions { return d.condition }

// UnknownValue returns the unknown-value component.
func (d *DfltTranslatorConfig) UnknownValue() unknowns.UnknownValues { return d.unknownValue }

// TypeEncoding returns the final type encoding.
func (d *DfltTranslatorConfig) TypeEncoding() combinators.TypeEncoding { return d.typeEncoding }

// DefaultEncoding returns the default encoding delegating to the default encodings.
func (d *DfltTranslatorConfig) DefaultEncoding() combinators.DefaultEncoding { return d.defaultEncoding }

// dfltDefaultEncoding is the Scala anonymous `new DefaultEncoding { ... }`.
type dfltDefaultEncoding struct {
	d *DfltTranslatorConfig
}

var _ combinators.DefaultEncoding = (*dfltDefaultEncoding)(nil)

func (e *dfltDefaultEncoding) Method(x *in.Method, ctx combinators.Context) util.MemberWriter[*vpr.Method] {
	return e.d.methodEncoding.MethodDefault(x, ctx)
}

func (e *dfltDefaultEncoding) Function(x *in.Function, ctx combinators.Context) util.MemberWriter[*vpr.Method] {
	return e.d.methodEncoding.FunctionDefault(x, ctx)
}

func (e *dfltDefaultEncoding) PureMethod(x *in.PureMethod, ctx combinators.Context) util.MemberWriter[*vpr.Function] {
	return e.d.pureMethodEnc.PureMethodDefault(x, ctx)
}

func (e *dfltDefaultEncoding) PureFunction(x *in.PureFunction, ctx combinators.Context) util.MemberWriter[*vpr.Function] {
	return e.d.pureMethodEnc.PureFunctionDefault(x, ctx)
}

func (e *dfltDefaultEncoding) MPredicate(x *in.MPredicate, ctx combinators.Context) util.MemberWriter[*vpr.Predicate] {
	return e.d.predicateEnc.MPredicateDefault(x, ctx)
}

func (e *dfltDefaultEncoding) FPredicate(x *in.FPredicate, ctx combinators.Context) util.MemberWriter[*vpr.Predicate] {
	return e.d.predicateEnc.FPredicateDefault(x, ctx)
}

func (e *dfltDefaultEncoding) GlobalVarDeclaration(x *in.GlobalVarDecl, ctx combinators.Context) util.MemberWriter[[]*vpr.Function] {
	return e.d.globalVarEnc.GlobalVarDeclarationDefault(x, ctx)
}
