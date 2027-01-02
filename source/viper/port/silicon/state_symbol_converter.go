// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/SymbolConverter.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// SymbolConverter: trait SymbolConverter
type SymbolConverter interface {
	ToSort(typ silver.Type) Sort
	ToSortSpecificId(name string, sorts []Sort) Identifier
	ToFunction(function *silver.DomainFunc, prog *silver.Program) Applicable
	ToFunction2(function *silver.DomainFunc, sorts []Sort, prog *silver.Program) *DomainFun
	ToFunction3(function *silver.Function, program *silver.Program) *HeapDepFun
}

// DefaultSymbolConverter extends SymbolConverter (extended-class form:
// DefaultSymbolConverter interface, DefaultSymbolConverterBase state/behaviour, NewDefaultSymbolConverter returns the interface).
type DefaultSymbolConverter interface {
	SymbolConverter
}

type DefaultSymbolConverterBase struct{ rt.SelfHolder;sourceConverter *sourceSymbolConverterOwner;sourceBuiltinAware *sourceBuiltinAwareOwner }

func (*DefaultSymbolConverterBase) InitDefaultSymbolConverter() {}

// self gives access to the overridable members: BuiltinDomainAwareSymbolConverter overrides toSort.
func (c *DefaultSymbolConverterBase) self() SymbolConverter { return c.Self().(SymbolConverter) }

type DefaultSymbolConverterImpl struct{ DefaultSymbolConverterBase }

func NewDefaultSymbolConverter() DefaultSymbolConverter {
	x := &DefaultSymbolConverterImpl{}
	x.InitSelf(x)
	x.InitDefaultSymbolConverter()
	return x
}

// ToSort: def toSort(typ: ast.Type): Sort
func (c *DefaultSymbolConverterBase) ToSort(typ silver.Type) Sort {
 if c.sourceConverter!=nil||c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SymbolConverter native toSort held"})}
	switch t := typ.(type) {
	case *silver.BoolT:
		return Bool
	case *silver.IntT:
		return Int
	case *silver.PermT:
		return Perm
	case *silver.RefT:
		return Ref
	case *silver.SeqType:
		return NewSeq(c.self().ToSort(t.ElementType()))
	case *silver.SetType:
		return NewSet(c.self().ToSort(t.ElementType()))
	case *silver.MultisetType:
		return NewMultiset(c.self().ToSort(t.ElementType()))
	case *silver.MapType:
		return NewMap(c.self().ToSort(t.KeyType()), c.self().ToSort(t.ValueType()))
	case *silver.DomainType:
		rt.Assert(t.IsConcrete(), func() string {
			return "Expected only concrete domain types, but found " + rt.Str(t)
		})
		return NewUserSort(IdentifierObj.Apply(rt.Str(t)))
	case *silver.BackendType:
		if v, ok := t.Interpretations().Lookup("SMTLIB"); ok {
			return NewSMTSort(IdentifierObj.Apply(v))
		}
		panic(rt.NewRuntimeException("Found backend type without SMTLIB name."))
	}
	// viper.silicon.utils.ast.ViperEmbedding(sort) unapply, then the error cases
	if sort, ok := siliconUtilsAst_ViperEmbedding_unapply(typ); ok {
		return sort
	}
	switch typ.(type) {
	case *silver.InternalTypeObjT:
		panic(rt.NewRuntimeException(fmt.Sprintf("Found unexpected type %s (%s)", rt.Str(typ), "InternalType$")))
	case *silver.TypeVar:
		panic(rt.NewRuntimeException(fmt.Sprintf("Found unexpected type %s (%s)", rt.Str(typ), "TypeVar")))
	case *silver.WandT:
		panic(rt.NewRuntimeException(fmt.Sprintf("Found unexpected type %s (%s)", rt.Str(typ), "Wand$")))
	}
	panic(rt.NewMatchError(typ))
}

// ToSortSpecificId: def toSortSpecificId(name: String, sorts: Seq[Sort]): Identifier = Identifier(name + sorts.mkString("[", ",", "]"))
func (c *DefaultSymbolConverterBase) ToSortSpecificId(name string, sorts []Sort) Identifier {
 if c.sourceConverter!=nil||c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SymbolConverter native function/specific id held"})}
	parts := make([]string, 0, len(sorts))
	for _, s := range sorts {
		parts = append(parts, rt.Str(s))
	}
	return IdentifierObj.Apply(name + "[" + strings.Join(parts, ",") + "]")
}

// ToFunction: def toFunction(function: ast.DomainFunc, program: ast.Program): terms.Applicable
func (c *DefaultSymbolConverterBase) ToFunction(function *silver.DomainFunc, program *silver.Program) Applicable {
 if c.sourceConverter!=nil||c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SymbolConverter native function/specific id held"})}
	inSorts := []Sort{}
	for _, a := range function.FormalArgs() {
		inSorts = append(inSorts, c.self().ToSort(a.Typ()))
	}
	outSort := c.self().ToSort(function.Typ())

	if function.Interpretation().IsEmpty() {
		all := append(append([]Sort{}, inSorts...), outSort)
		return c.self().ToFunction2(function, all, program)
	}
	return SMTFunObj.Apply2(IdentifierObj.Apply(function.Interpretation().Get()), inSorts, outSort)
}

// ToFunction2: def toFunction(function: ast.DomainFunc, sorts: Seq[Sort], program: ast.Program): terms.DomainFun
func (c *DefaultSymbolConverterBase) ToFunction2(function *silver.DomainFunc, sorts []Sort, program *silver.Program) *DomainFun {
 if c.sourceConverter!=nil||c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SymbolConverter native function/specific id held"})}
	rt.Assert(len(sorts) > 0, func() string { return "Expected at least one sort, but found none" })
	inSorts := sorts[:len(sorts)-1]
	outSort := sorts[len(sorts)-1]
	domainFunc := program.FindDomainFunctionOptionally(function.Name())
	var id Identifier
	if domainFunc.IsEmpty() {
		id = IdentifierObj.Apply(function.Name())
	} else {
		id = c.self().ToSortSpecificId(function.Name(), []Sort{outSort})
	}
	return DomainFunObj.Apply2(id, inSorts, outSort)
}

// ToFunction3: def toFunction(function: ast.Function, program: ast.Program): terms.HeapDepFun
func (c *DefaultSymbolConverterBase) ToFunction3(function *silver.Function, program *silver.Program) *HeapDepFun {
 if c.sourceConverter!=nil||c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SymbolConverter native function/specific id held"})}
	if VerifierObj.Config().MaskHeapMode().Apply() {
		resources := MaskHeapSupporter.GetResourceSeq(function.Pres(), program)
		heapSorts := []Sort{}
		for _, r := range resources {
			switch x := r.(type) {
			case *silver.Field:
				heapSorts = append(heapSorts, NewHeapSort(c.self().ToSort(x.Typ())))
			case *MagicWandIdentifier:
				heapSorts = append(heapSorts, WandHeapSort)
			default:
				heapSorts = append(heapSorts, PredHeapSort)
			}
		}
		inSorts := append([]Sort{}, heapSorts...)
		for _, a := range function.FormalArgs() {
			inSorts = append(inSorts, c.self().ToSort(a.Typ()))
		}
		outSort := c.self().ToSort(function.Typ())
		return HeapDepFunObj.Apply2(IdentifierObj.Apply(function.Name()), inSorts, outSort)
	}
	inSorts := []Sort{Snap}
	for _, a := range function.FormalArgs() {
		inSorts = append(inSorts, c.self().ToSort(a.Typ()))
	}
	outSort := c.self().ToSort(function.Typ())
	return HeapDepFunObj.Apply2(IdentifierObj.Apply(function.Name()), inSorts, outSort)
}

// siliconUtilsAst_ViperEmbedding_unapply stands for the unapply of
// viper.silicon.utils.ast.ViperEmbedding, which extracts the sort of an embedded Viper type.
func siliconUtilsAst_ViperEmbedding_unapply(typ silver.Type) (Sort, bool) {
	if e, ok := typ.(*ViperEmbedding); ok {
		return e.EmbeddedSort(), true
	}
	return nil, false
}
