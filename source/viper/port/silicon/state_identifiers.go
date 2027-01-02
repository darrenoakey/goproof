// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/Identifiers.scala

package silicon

import (
 "gobra-direct/viper/silver"
	"fmt"

	"gobra-direct/viper/rt"
)

// Identifier: sealed trait Identifier { def name: String; def rename(fn: String => String): Identifier }
type Identifier interface {
	Is_Identifier()
	Name() string
	Rename(fn func(string) string) Identifier
	WithSuffix(suffix string) *SuffixedIdentifier
	WithSuffix2(separator string, suffix string) *SuffixedIdentifier
}

/* TODO: Remove object Identifier, make concrete identifiers' constructors private, and force all
         clients to go through an IdentifierFactory.
*/

// IdentifierObjT: object Identifier
type IdentifierObjT struct{ _ byte;sourceIdentifier *sourceIdentifierModuleOwner }

var IdentifierObj = &IdentifierObjT{}

// DefaultSeparator: val defaultSeparator = "@"
func (x *IdentifierObjT) DefaultSeparator() string { if x.sourceIdentifier!=nil{if !sourceIdentifierModuleKnown(x,x.sourceIdentifier.witness){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Identifier module owner unavailable"})};return x.sourceIdentifier.defaultSeparator};return "@" }

// Apply: def apply(name: String): Identifier = SimpleIdentifier(name)
func (x *IdentifierObjT) Apply(name string) Identifier { x.requireOrdinaryIdentifierModule();return NewSimpleIdentifier(name) }

// Apply2: def apply(prefix: String, separator: String, suffix: String): SuffixedIdentifier = SuffixedIdentifier(prefix, separator, suffix)
func (x *IdentifierObjT) Apply2(prefix string, separator string, suffix string) *SuffixedIdentifier {
 x.requireOrdinaryIdentifierModule()
	return SuffixedIdentifierObj.Apply(prefix, separator, suffix)
}

// SimpleIdentifier: case class SimpleIdentifier(name: String) extends Identifier
type SimpleIdentifier struct {
 sourceSimple *sourceSimpleIdentifierOwner
	name string
}

func NewSimpleIdentifier(name string) *SimpleIdentifier { return &SimpleIdentifier{name: name} }

func (x *SimpleIdentifier) Name() string { if x.sourceSimple!=nil&&!sourceSimpleIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source SimpleIdentifier name"})};return x.name }

// Rename: def rename(fn: String => String): SimpleIdentifier = SimpleIdentifier(fn(name))
func (x *SimpleIdentifier) Rename(fn func(string) string) Identifier {
 if x.sourceSimple!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SimpleIdentifier rename held"})}
	return NewSimpleIdentifier(fn(x.name))
}

// WithSuffix: def withSuffix(suffix: String): SuffixedIdentifier = withSuffix(Identifier.defaultSeparator, suffix)
func (x *SimpleIdentifier) WithSuffix(suffix string) *SuffixedIdentifier {
	return x.WithSuffix2(IdentifierObj.DefaultSeparator(), suffix)
}

// WithSuffix2: def withSuffix(separator: String, suffix: String): SuffixedIdentifier = SuffixedIdentifier(name, separator, suffix)
func (x *SimpleIdentifier) WithSuffix2(separator string, suffix string) *SuffixedIdentifier {
 if x.sourceSimple!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SimpleIdentifier suffix held"})}
	return SuffixedIdentifierObj.Apply(x.name, separator, suffix)
}

// String: override val toString: String = name
func (x *SimpleIdentifier) String() string         { if x.sourceSimple!=nil&&!sourceSimpleIdentifierKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source SimpleIdentifier string"})};return x.name }
func (*SimpleIdentifier) Is_Identifier()           {}
func (*SimpleIdentifier) ProductPrefix() string    { return "SimpleIdentifier" }
func (x *SimpleIdentifier) ProductElements() []any { if x.sourceSimple!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SimpleIdentifier native product held"})};return []any{x.name} }

// SuffixedIdentifier: case class SuffixedIdentifier(prefix: Identifier, separator: String, suffix: String) extends Identifier
type SuffixedIdentifier struct {
 sourceSuffixed *sourceSuffixedIdentifierOwner
	prefix    Identifier
	separator string
	suffix    string
	name      string
}

func NewSuffixedIdentifier(prefix Identifier, separator string, suffix string) *SuffixedIdentifier {
 if sourceIdentifierMarked(prefix){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SuffixedIdentifier native constructor held"})}
	_, isSuffixed := prefix.(*SuffixedIdentifier)
	rt.Assert(!isSuffixed, func() string {
		return fmt.Sprintf("A SuffixedIdentifier (%s) may not be the prefix of a SuffixedIdentifier", rt.Str(prefix))
	})
	x := &SuffixedIdentifier{prefix: prefix, separator: separator, suffix: suffix}
	x.name = fmt.Sprintf("%s%s%s", rt.Str(prefix), separator, suffix)
	return x
}

func (x *SuffixedIdentifier) Prefix() Identifier { if x.sourceSuffixed!=nil{x.requireSourceSuffixed()}; return x.prefix }
func (x *SuffixedIdentifier) Separator() string  { if x.sourceSuffixed!=nil{x.requireSourceSuffixed()}; return x.separator }
func (x *SuffixedIdentifier) Suffix() string     { if x.sourceSuffixed!=nil{x.requireSourceSuffixed()}; return x.suffix }
func (x *SuffixedIdentifier) Name() string       { if x.sourceSuffixed!=nil{x.requireSourceSuffixed()}; return x.name }
func (*SuffixedIdentifier) Is_Identifier()       {}

// Rename: def rename(fn: String => String): SuffixedIdentifier = SuffixedIdentifier(prefix.rename(fn), separator, suffix)
func (x *SuffixedIdentifier) Rename(fn func(string) string) Identifier { x.requireOrdinarySuffixed();
	return NewSuffixedIdentifier(x.prefix.Rename(fn), x.separator, x.suffix)
}

// WithSuffix: def withSuffix(suffix: String): SuffixedIdentifier
func (x *SuffixedIdentifier) WithSuffix(suffix string) *SuffixedIdentifier { x.requireOrdinarySuffixed();
	return x.WithSuffix2(IdentifierObj.DefaultSeparator(), suffix)
}

// WithSuffix2: this.copy(separator = separator, suffix = suffix)
func (x *SuffixedIdentifier) WithSuffix2(separator string, suffix string) *SuffixedIdentifier { x.requireOrdinarySuffixed();
	return NewSuffixedIdentifier(x.prefix, separator, suffix)
}

// String: override val toString: String = name
func (x *SuffixedIdentifier) String() string      { if x.sourceSuffixed!=nil{x.requireSourceSuffixed()}; return x.name }
func (*SuffixedIdentifier) ProductPrefix() string { return "SuffixedIdentifier" }
func (x *SuffixedIdentifier) ProductElements() []any { x.requireOrdinarySuffixed();
	return []any{x.prefix, x.separator, x.suffix}
}

// SuffixedIdentifierObjT: object SuffixedIdentifier extends ((String, String, String) => SuffixedIdentifier)
type SuffixedIdentifierObjT struct{ _ byte }

var SuffixedIdentifierObj = &SuffixedIdentifierObjT{}

// Apply: def apply(prefix: String, separator: String, suffix: String): SuffixedIdentifier
func (*SuffixedIdentifierObjT) Apply(prefix string, separator string, suffix string) *SuffixedIdentifier {
	return NewSuffixedIdentifier(NewSimpleIdentifier(prefix), separator, suffix)
}

// SortBasedIdentifier: case class SortBasedIdentifier(template: String, sorts: Seq[Sort]) extends Identifier
type SortBasedIdentifier struct {
 sourceSortBased *sourceSortBasedIdentifierOwner
	template string
	sorts    []Sort
	name     string
}

func NewSortBasedIdentifier(template string, sorts []Sort) *SortBasedIdentifier {
 for _,sort:=range sorts{if sourceSortMarked(sort){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SortBasedIdentifier native constructor held"})}}
	args := make([]any, 0, len(sorts))
	for _, s := range sorts {
		args = append(args, rt.Str(s))
	}
	x := &SortBasedIdentifier{template: template, sorts: sorts}
	x.name = fmt.Sprintf(template, args...)
	return x
}

func (x *SortBasedIdentifier) Template() string { if x.sourceSortBased!=nil{x.requireSourceSortBased()}; return x.template }
func (x *SortBasedIdentifier) Sorts() []Sort    { x.requireOrdinarySortBased(); return x.sorts }
func (x *SortBasedIdentifier) Name() string     { if x.sourceSortBased!=nil{x.requireSourceSortBased()}; return x.name }
func (*SortBasedIdentifier) Is_Identifier()     {}

// Rename: def rename(fn: String => String): SortBasedIdentifier = SortBasedIdentifier(fn(template), sorts)
//
// Note: Only renames the template, not the sorts; i.e. fn is only applied to the template.
func (x *SortBasedIdentifier) Rename(fn func(string) string) Identifier { x.requireOrdinarySortBased();
	return NewSortBasedIdentifier(fn(x.template), x.sorts)
}

// WithSuffix: def withSuffix(suffix: String): SuffixedIdentifier
func (x *SortBasedIdentifier) WithSuffix(suffix string) *SuffixedIdentifier { x.requireOrdinarySortBased();
	return x.WithSuffix2(IdentifierObj.DefaultSeparator(), suffix)
}

// WithSuffix2: def withSuffix(separator: String, suffix: String): SuffixedIdentifier = SuffixedIdentifier(this, separator, suffix)
func (x *SortBasedIdentifier) WithSuffix2(separator string, suffix string) *SuffixedIdentifier { x.requireOrdinarySortBased();
	return NewSuffixedIdentifier(x, separator, suffix)
}

// String: override val toString: String = name
func (x *SortBasedIdentifier) String() string         { if x.sourceSortBased!=nil{x.requireSourceSortBased()}; return x.name }
func (*SortBasedIdentifier) ProductPrefix() string    { return "SortBasedIdentifier" }
func (x *SortBasedIdentifier) ProductElements() []any { x.requireOrdinarySortBased(); return []any{x.template, x.sorts} }

// IdentifierFactory: trait IdentifierFactory { def separator: String; def fresh(name: String): Identifier }
type IdentifierFactory interface {
	Separator() string
	Fresh(name string) Identifier
}

// DefaultIdentifierFactory: class DefaultIdentifierFactory(namespace: String) extends IdentifierFactory with StatefulComponent
type DefaultIdentifierFactory struct {
 sourceFactory *sourceDefaultIdentifierFactoryOwner
	namespace string
	ids       *Counter
	separator string
}

func NewDefaultIdentifierFactory(namespace string) *DefaultIdentifierFactory {
	return &DefaultIdentifierFactory{namespace: namespace, ids: NewCounter(0), separator: IdentifierObj.DefaultSeparator()}
}

func (x *DefaultIdentifierFactory) Ids() *Counter     { if x.sourceFactory!=nil{x.requireSourceIdentifierFactory()};return x.ids }
func (x *DefaultIdentifierFactory) Separator() string { if x.sourceFactory!=nil{x.requireSourceIdentifierFactory()};return x.separator }

// Fresh: def fresh(name: String): Identifier
func (x *DefaultIdentifierFactory) Fresh(name string) Identifier {
 if x.sourceFactory!=nil{v,k:=sourceDefaultIdentifierFactoryFresh(x,name);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source identifier fresh unavailable"})};return v}
	return SuffixedIdentifierObj.Apply(name, x.separator, fmt.Sprintf("%d%s%s", x.ids.Next(), x.separator, x.namespace))
}

// Start: def start(): Unit = {}
func (*DefaultIdentifierFactory) Start() {}

// Reset: def reset(): Unit = { ids.reset() }
func (x *DefaultIdentifierFactory) Reset() { if x.sourceFactory!=nil{if !sourceDefaultIdentifierFactoryReset(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source identifier factory reset unavailable"})};return};x.ids.Reset() }

// Stop: def stop(): Unit = {}
func (*DefaultIdentifierFactory) Stop() {}
