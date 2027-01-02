// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/reporter/package.scala

package silver

import (
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
)

// Time is the package-object type Time: in milliseconds.
type Time = int64

// File is the package-object type File = java.nio.file.Path.
type File = *rt.Path

// Entity is the closed Silver Member family with Serializable. At this
// source pin, Field, Predicate, Method, Function, and Domain are case
// classes; Scala adds Serializable to their parents. ExtensionMember
// explicitly extends Serializable. There is no additional lawful Member
// implementation to exclude from the portable alias.
type Entity = Member

// DefPosition is the package-object type DefPosition.
type DefPosition = Position

// DefScope is the package-object type DefScope.
type DefScope = AbstractSourcePosition

// ViperType is the package-object type ViperType.
type ViperType = Type

// ReporterPkgT is the package object reporter.
type ReporterPkgT struct{ _ byte }

var ReporterPkg = &ReporterPkgT{}

var reporterPkgWhitespaceRun = regexp.MustCompile(`[ \t\n\x0B\f\r]+`)

// Print is the def print: FIXME: treat the natural delimiters and insert `;` where needed.
func (*ReporterPkgT) Print(e Entity) string {
	s := strings.ReplaceAll(e.String(), "\n", " ")
	return reporterPkgWhitespaceRun.ReplaceAllString(s, " ")
}

// SymbolKind is the sealed trait SymbolKind.
type SymbolKind interface {
	Is_SymbolKind()
	// Name is the val name.
	Name() string
}

// TypedSymbol is the sealed trait TypedSymbol extends SymbolKind.
type TypedSymbol interface {
	SymbolKind
	Is_TypedSymbol()
	// ViperType is the val viperType.
	ViperType() ViperType
}

// ViperDomainT is the case object ViperDomain.
type ViperDomainT struct{ _ byte }

var ViperDomain = &ViperDomainT{}

func (*ViperDomainT) Is_SymbolKind()         {}
func (*ViperDomainT) Name() string           { return "Domain" }
func (*ViperDomainT) ProductPrefix() string  { return "ViperDomain" }
func (*ViperDomainT) ProductElements() []any { return nil }

// ViperAxiomT is the case object ViperAxiom.
type ViperAxiomT struct{ _ byte }

var ViperAxiom = &ViperAxiomT{}

func (*ViperAxiomT) Is_SymbolKind()         {}
func (*ViperAxiomT) Name() string           { return "Axiom" }
func (*ViperAxiomT) ProductPrefix() string  { return "ViperAxiom" }
func (*ViperAxiomT) ProductElements() []any { return nil }

// ViperFunctionT is the case object ViperFunction.
type ViperFunctionT struct{ _ byte }

var ViperFunction = &ViperFunctionT{}

func (*ViperFunctionT) Is_SymbolKind()         {}
func (*ViperFunctionT) Name() string           { return "Function" }
func (*ViperFunctionT) ProductPrefix() string  { return "ViperFunction" }
func (*ViperFunctionT) ProductElements() []any { return nil }

// ViperPredicateT is the case object ViperPredicate.
type ViperPredicateT struct{ _ byte }

var ViperPredicate = &ViperPredicateT{}

func (*ViperPredicateT) Is_SymbolKind()         {}
func (*ViperPredicateT) Name() string           { return "Predicate" }
func (*ViperPredicateT) ProductPrefix() string  { return "ViperPredicate" }
func (*ViperPredicateT) ProductElements() []any { return nil }

// ViperField is the case class ViperField(viperType).
type ViperField struct {
	viperType ViperType
}

func NewViperField(viperType ViperType) *ViperField { return &ViperField{viperType} }

func (*ViperField) Is_SymbolKind()           {}
func (*ViperField) Is_TypedSymbol()          {}
func (v *ViperField) ViperType() ViperType   { return v.viperType }
func (*ViperField) Name() string             { return "Field" }
func (*ViperField) ProductPrefix() string    { return "ViperField" }
func (v *ViperField) ProductElements() []any { return []any{v.viperType} }

// ViperMethodT is the case object ViperMethod.
type ViperMethodT struct{ _ byte }

var ViperMethod = &ViperMethodT{}

func (*ViperMethodT) Is_SymbolKind()         {}
func (*ViperMethodT) Name() string           { return "Method" }
func (*ViperMethodT) ProductPrefix() string  { return "ViperMethod" }
func (*ViperMethodT) ProductElements() []any { return nil }

// ViperArgument is the case class ViperArgument(viperType).
type ViperArgument struct {
	viperType ViperType
}

func NewViperArgument(viperType ViperType) *ViperArgument { return &ViperArgument{viperType} }

func (*ViperArgument) Is_SymbolKind()           {}
func (*ViperArgument) Is_TypedSymbol()          {}
func (v *ViperArgument) ViperType() ViperType   { return v.viperType }
func (*ViperArgument) Name() string             { return "Argument" }
func (*ViperArgument) ProductPrefix() string    { return "ViperArgument" }
func (v *ViperArgument) ProductElements() []any { return []any{v.viperType} }

// ViperReturnParameter is the case class ViperReturnParameter(viperType).
type ViperReturnParameter struct {
	viperType ViperType
}

func NewViperReturnParameter(viperType ViperType) *ViperReturnParameter {
	return &ViperReturnParameter{viperType}
}

func (*ViperReturnParameter) Is_SymbolKind()           {}
func (*ViperReturnParameter) Is_TypedSymbol()          {}
func (v *ViperReturnParameter) ViperType() ViperType   { return v.viperType }
func (*ViperReturnParameter) Name() string             { return "Return" }
func (*ViperReturnParameter) ProductPrefix() string    { return "ViperReturnParameter" }
func (v *ViperReturnParameter) ProductElements() []any { return []any{v.viperType} }

// ViperUntypedLocalDefinitionT is the case object ViperUntypedLocalDefinition (e.g. a label).
type ViperUntypedLocalDefinitionT struct{ _ byte }

var ViperUntypedLocalDefinition = &ViperUntypedLocalDefinitionT{}

func (*ViperUntypedLocalDefinitionT) Is_SymbolKind()         {}
func (*ViperUntypedLocalDefinitionT) Name() string           { return "Local" }
func (*ViperUntypedLocalDefinitionT) ProductPrefix() string  { return "ViperUntypedLocalDefinition" }
func (*ViperUntypedLocalDefinitionT) ProductElements() []any { return nil }

// ViperTypedLocalDefinition is the case class ViperTypedLocalDefinition(viperType) (e.g. var x:Int).
type ViperTypedLocalDefinition struct {
	viperType ViperType
}

func NewViperTypedLocalDefinition(viperType ViperType) *ViperTypedLocalDefinition {
	return &ViperTypedLocalDefinition{viperType}
}

func (*ViperTypedLocalDefinition) Is_SymbolKind()           {}
func (*ViperTypedLocalDefinition) Is_TypedSymbol()          {}
func (v *ViperTypedLocalDefinition) ViperType() ViperType   { return v.viperType }
func (*ViperTypedLocalDefinition) Name() string             { return "Local" }
func (*ViperTypedLocalDefinition) ProductPrefix() string    { return "ViperTypedLocalDefinition" }
func (v *ViperTypedLocalDefinition) ProductElements() []any { return []any{v.viperType} }

// Definition is the case class Definition(name, typ, location, scope).
type Definition struct {
	name     string
	typ      SymbolKind
	location DefPosition
	scope    rt.Option[DefScope]
}

func NewDefinition(name string, typ SymbolKind, location DefPosition, scope rt.Option[DefScope]) *Definition {
	return &Definition{name, typ, location, scope}
}

// NewDefinitionDefault applies the upstream scope default, None.
func NewDefinitionDefault(name string, typ SymbolKind, location DefPosition) *Definition {
	return NewDefinition(name, typ, location, rt.None[DefScope]())
}

func (d *Definition) Name() string               { return d.name }
func (d *Definition) Typ() SymbolKind            { return d.typ }
func (d *Definition) Location() DefPosition      { return d.location }
func (d *Definition) Scope() rt.Option[DefScope] { return d.scope }
func (*Definition) ProductPrefix() string        { return "Definition" }
func (d *Definition) ProductElements() []any     { return []any{d.name, d.typ, d.location, d.scope} }

// Import is the case class Import(file, from).
type Import struct {
	file File
	from rt.Option[DefScope]
}

func NewImport(file File, from rt.Option[DefScope]) *Import { return &Import{file, from} }

func (i *Import) File() File                { return i.file }
func (i *Import) From() rt.Option[DefScope] { return i.from }
func (*Import) ProductPrefix() string       { return "Import" }
func (i *Import) ProductElements() []any    { return []any{i.file, i.from} }
