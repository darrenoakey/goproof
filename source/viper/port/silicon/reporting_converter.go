// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/reporting/Converter.scala

package silicon

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// ExtractedModel is the model extracted from the prover, with its entries keyed by name.
type ExtractedModel struct {
	entries  rt.Map[string, ExtractedModelEntry]
	toString rt.Lazy[string]
}

// NewExtractedModel constructs an ExtractedModel.
func NewExtractedModel(entries rt.Map[string, ExtractedModelEntry]) *ExtractedModel {
	return &ExtractedModel{entries: entries}
}

func (*ExtractedModel) Is_ExtractedModel()                             {}
func (m *ExtractedModel) Entries() rt.Map[string, ExtractedModelEntry] { return m.entries }

// String is the lazy toString of ExtractedModel.
func (m *ExtractedModel) String() string {
	return m.toString.Get(func() string {
		return rt.MkString(rt.Map1(m.entries.Entries(), func(kv rt.Tuple2[string, ExtractedModelEntry]) string {
			return fmt.Sprintf("%s <- %s", kv.F1, kv.F2.String())
		}), "", "\n", "")
	})
}

func (*ExtractedModel) ProductPrefix() string    { return "ExtractedModel" }
func (m *ExtractedModel) ProductElements() []any { return []any{m.entries} }

// ExtractedModelEntry is the sealed trait of the extracted model entries.
type ExtractedModelEntry interface {
	Is_ExtractedModelEntry()
	AsValueEntry() silver.ValueEntry
	String() string
}

// converterRationalOrQ renders an optional rational like `Option[Rational].getOrElse("?")` does.
func converterRationalOrQ(o rt.Option[*silver.Common_Rational]) string {
	if o.IsDefined() {
		return o.Get().String()
	}
	return "?"
}

// converterScalaSplit splits like java.lang.String.split does: trailing empty strings are removed, but a string
// without any match is returned as the only element (also if it is empty).
func converterScalaSplit(s string, sep string) []string {
	if !strings.Contains(s, sep) {
		return []string{s}
	}
	parts := strings.Split(s, sep)
	for len(parts) > 0 && parts[len(parts)-1] == "" {
		parts = parts[:len(parts)-1]
	}
	return parts
}

// classes for extracted Model Entries

// LitIntEntry is an integer literal entry.
type LitIntEntry struct {
	value        *big.Int
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewLitIntEntry constructs a LitIntEntry.
func NewLitIntEntry(value *big.Int) *LitIntEntry { return &LitIntEntry{value: value} }

func (*LitIntEntry) Is_ExtractedModelEntry() {}
func (x *LitIntEntry) Value() *big.Int       { return x.value }

// String is the lazy toString of LitIntEntry.
func (x *LitIntEntry) String() string {
	return x.toString.Get(func() string { return x.value.String() })
}

// AsValueEntry is the lazy asValueEntry of LitIntEntry.
func (x *LitIntEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry {
		if x.value.Sign() < 0 {
			neg := new(big.Int).Neg(x.value)
			return silver.NewApplicationEntry("-", []silver.ValueEntry{silver.NewConstantEntry(neg.String())})
		}
		return silver.NewConstantEntry(x.value.String())
	})
}
func (*LitIntEntry) ProductPrefix() string    { return "LitIntEntry" }
func (x *LitIntEntry) ProductElements() []any { return []any{x.value} }

// LitBoolEntry is a boolean literal entry.
type LitBoolEntry struct {
	value        bool
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewLitBoolEntry constructs a LitBoolEntry.
func NewLitBoolEntry(value bool) *LitBoolEntry { return &LitBoolEntry{value: value} }

func (*LitBoolEntry) Is_ExtractedModelEntry() {}
func (x *LitBoolEntry) Value() bool           { return x.value }

// String is the lazy toString of LitBoolEntry.
func (x *LitBoolEntry) String() string {
	return x.toString.Get(func() string { return fmt.Sprint(x.value) })
}

// AsValueEntry is the lazy asValueEntry of LitBoolEntry.
func (x *LitBoolEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(fmt.Sprint(x.value)) })
}
func (*LitBoolEntry) ProductPrefix() string    { return "LitBoolEntry" }
func (x *LitBoolEntry) ProductElements() []any { return []any{x.value} }

// LitPermEntry is a permission literal entry.
type LitPermEntry struct {
	value        *silver.Common_Rational
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewLitPermEntry constructs a LitPermEntry.
func NewLitPermEntry(value *silver.Common_Rational) *LitPermEntry { return &LitPermEntry{value: value} }

func (*LitPermEntry) Is_ExtractedModelEntry()          {}
func (x *LitPermEntry) Value() *silver.Common_Rational { return x.value }

// String is the lazy toString of LitPermEntry.
func (x *LitPermEntry) String() string {
	return x.toString.Get(func() string { return x.value.String() })
}

// AsValueEntry is the lazy asValueEntry of LitPermEntry.
func (x *LitPermEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.value.String()) })
}
func (*LitPermEntry) ProductPrefix() string    { return "LitPermEntry" }
func (x *LitPermEntry) ProductElements() []any { return []any{x.value} }

// RefEntry is a reference entry with its fields.
type RefEntry struct {
	name         string
	fields       rt.Map[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]]
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewRefEntry constructs a RefEntry.
func NewRefEntry(name string, fields rt.Map[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]]) *RefEntry {
	return &RefEntry{name: name, fields: fields}
}

func (*RefEntry) Is_ExtractedModelEntry() {}
func (x *RefEntry) Name() string          { return x.name }
func (x *RefEntry) Fields() rt.Map[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]] {
	return x.fields
}

// String is the lazy toString of RefEntry.
func (x *RefEntry) String() string {
	return x.toString.Get(func() string {
		buf := rt.MkString(rt.Map1(x.fields.Entries(), func(kv rt.Tuple2[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]]) string {
			return fmt.Sprintf("\t%s(perm: %s) <- %s\n", kv.F1, converterRationalOrQ(kv.F2.F2),
				strings.Join(converterScalaSplit(kv.F2.F1.String(), "\n"), "\n\t"))
		}), "", "", "")
		return fmt.Sprintf("Ref (%s) {\n%s}", x.name, buf)
	})
}

// AsValueEntry is the lazy asValueEntry of RefEntry.
func (x *RefEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*RefEntry) ProductPrefix() string    { return "RefEntry" }
func (x *RefEntry) ProductElements() []any { return []any{x.name, x.fields} }

// NullRefEntry is a null reference entry.
type NullRefEntry struct {
	name         string
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewNullRefEntry constructs a NullRefEntry.
func NewNullRefEntry(name string) *NullRefEntry { return &NullRefEntry{name: name} }

func (*NullRefEntry) Is_ExtractedModelEntry() {}
func (x *NullRefEntry) Name() string          { return x.name }

// String is the lazy toString of NullRefEntry.
func (x *NullRefEntry) String() string {
	return x.toString.Get(func() string { return fmt.Sprintf("Null(%s)", x.name) })
}

// AsValueEntry is the lazy asValueEntry of NullRefEntry.
func (x *NullRefEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*NullRefEntry) ProductPrefix() string    { return "NullRefEntry" }
func (x *NullRefEntry) ProductElements() []any { return []any{x.name} }

// RecursiveRefEntry is an entry for a recursive reference.
type RecursiveRefEntry struct {
	name         string
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewRecursiveRefEntry constructs a RecursiveRefEntry.
func NewRecursiveRefEntry(name string) *RecursiveRefEntry { return &RecursiveRefEntry{name: name} }

func (*RecursiveRefEntry) Is_ExtractedModelEntry() {}
func (x *RecursiveRefEntry) Name() string          { return x.name }

// String is the lazy toString of RecursiveRefEntry.
func (x *RecursiveRefEntry) String() string {
	return x.toString.Get(func() string { return fmt.Sprintf("recursive reference to %s", x.name) })
}

// AsValueEntry is the lazy asValueEntry of RecursiveRefEntry.
func (x *RecursiveRefEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*RecursiveRefEntry) ProductPrefix() string    { return "RecursiveRefEntry" }
func (x *RecursiveRefEntry) ProductElements() []any { return []any{x.name} }

// VarEntry is a variable entry.
type VarEntry struct {
	name         string
	sort         Sort
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewVarEntry constructs a VarEntry.
func NewVarEntry(name string, sort Sort) *VarEntry { return &VarEntry{name: name, sort: sort} }

func (*VarEntry) Is_ExtractedModelEntry() {}
func (x *VarEntry) Name() string          { return x.name }
func (x *VarEntry) Sort() Sort            { return x.sort }

// String is the lazy toString of VarEntry.
func (x *VarEntry) String() string {
	return x.toString.Get(func() string { return x.name })
}

// AsValueEntry is the lazy asValueEntry of VarEntry.
func (x *VarEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*VarEntry) ProductPrefix() string    { return "VarEntry" }
func (x *VarEntry) ProductElements() []any { return []any{x.name, x.sort} }

// OtherEntry is an entry of an unresolved value; problem defaults to "".
type OtherEntry struct {
	value        string
	problem      string
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewOtherEntry constructs an OtherEntry (Scala default problem = "" passed explicitly).
func NewOtherEntry(value string, problem string) *OtherEntry {
	return &OtherEntry{value: value, problem: problem}
}

func (*OtherEntry) Is_ExtractedModelEntry() {}
func (x *OtherEntry) Value() string         { return x.value }
func (x *OtherEntry) Problem() string       { return x.problem }

// String is the lazy toString of OtherEntry.
func (x *OtherEntry) String() string {
	return x.toString.Get(func() string { return fmt.Sprintf("%s [%s]", x.value, x.problem) })
}

// AsValueEntry is the lazy asValueEntry of OtherEntry.
func (x *OtherEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.value) })
}
func (*OtherEntry) ProductPrefix() string    { return "OtherEntry" }
func (x *OtherEntry) ProductElements() []any { return []any{x.value, x.problem} }

// converterEntryStrings is xs.map(_.toString).
func converterEntryStrings(xs []ExtractedModelEntry) []string {
	out := make([]string, 0, len(xs))
	for _, x := range xs {
		out = append(out, x.String())
	}
	return out
}

// converterJoin is xs.map(_.toString).mkString(sep).
func converterJoin(xs []ExtractedModelEntry, sep string) string {
	return strings.Join(converterEntryStrings(xs), sep)
}

// converterSeqEqual is the Scala Seq equality of two entry sequences.
func converterSeqEqual(a, b []ExtractedModelEntry) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !rt.Equal(a[i], b[i]) {
			return false
		}
	}
	return true
}

// converterDoubleToInt is Scala's Double.toInt (truncation, NaN to 0, saturation at the Int range).
func converterDoubleToInt(f float64) int {
	switch {
	case math.IsNaN(f):
		return 0
	case f >= math.MaxInt32:
		return math.MaxInt32
	case f <= math.MinInt32:
		return math.MinInt32
	default:
		return int(f)
	}
}

// converterNumberFormatException is java.lang.NumberFormatException, a subclass of IllegalArgumentException.
func converterNumberFormatException(s string) error {
	return &rt.IllegalArgumentException{Throwable: rt.NewThrowable("java.lang.NumberFormatException", fmt.Sprintf("For input string: \"%s\"", s))}
}

// converterDouble is Scala's String.toDouble, which throws NumberFormatException on bad input and yields an
// infinity (or zero) for literals outside of the Double range.
func converterDouble(s string) float64 {
	x, err := strconv.ParseFloat(strings.TrimSpace(s), 64)
	if err != nil && !errors.Is(err, strconv.ErrRange) {
		panic(converterNumberFormatException(s))
	}
	return x
}

// converterBigInt is Scala's BigInt(String), which throws NumberFormatException on bad input.
func converterBigInt(s string) *big.Int {
	n, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic(converterNumberFormatException(s))
	}
	return n
}

// SeqEntry is a sequence entry.
type SeqEntry struct {
	name         string
	values       []ExtractedModelEntry
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewSeqEntry constructs a SeqEntry.
func NewSeqEntry(name string, values []ExtractedModelEntry) *SeqEntry {
	return &SeqEntry{name: name, values: values}
}

func (*SeqEntry) Is_ExtractedModelEntry()         {}
func (x *SeqEntry) Name() string                  { return x.name }
func (x *SeqEntry) Values() []ExtractedModelEntry { return x.values }

// String is the lazy toString of SeqEntry.
func (x *SeqEntry) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("(%s): [%s]", x.name, converterJoin(x.values, ", "))
	})
}

// AsValueEntry is the lazy asValueEntry of SeqEntry.
func (x *SeqEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*SeqEntry) ProductPrefix() string    { return "SeqEntry" }
func (x *SeqEntry) ProductElements() []any { return []any{x.name, x.values} }

// SetEntry is a set entry.
type SetEntry struct {
	name         string
	values       rt.Set[ExtractedModelEntry]
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewSetEntry constructs a SetEntry.
func NewSetEntry(name string, values rt.Set[ExtractedModelEntry]) *SetEntry {
	return &SetEntry{name: name, values: values}
}

func (*SetEntry) Is_ExtractedModelEntry()               {}
func (x *SetEntry) Name() string                        { return x.name }
func (x *SetEntry) Values() rt.Set[ExtractedModelEntry] { return x.values }

// String is the lazy toString of SetEntry.
func (x *SetEntry) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("(%s): {%s}", x.name, converterJoin(x.values.ToSeq(), ", "))
	})
}

// AsValueEntry is the lazy asValueEntry of SetEntry.
func (x *SetEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*SetEntry) ProductPrefix() string    { return "SetEntry" }
func (x *SetEntry) ProductElements() []any { return []any{x.name, x.values} }

// MultiSetEntry is a multiset entry.
type MultiSetEntry struct {
	name         string
	values       rt.Map[ExtractedModelEntry, int]
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewMultiSetEntry constructs a MultiSetEntry.
func NewMultiSetEntry(name string, values rt.Map[ExtractedModelEntry, int]) *MultiSetEntry {
	return &MultiSetEntry{name: name, values: values}
}

func (*MultiSetEntry) Is_ExtractedModelEntry()                    {}
func (x *MultiSetEntry) Name() string                             { return x.name }
func (x *MultiSetEntry) Values() rt.Map[ExtractedModelEntry, int] { return x.values }

// String is the lazy toString of MultiSetEntry.
func (x *MultiSetEntry) String() string {
	return x.toString.Get(func() string {
		parts := make([]string, 0)
		for _, kv := range x.values.Entries() {
			// Scala renders each (key, count) pair of the Map as a Tuple2
			parts = append(parts, fmt.Sprintf("(%s,%d)", kv.F1.String(), kv.F2))
		}
		return fmt.Sprintf("(%s): {%s}", x.name, strings.Join(parts, ", "))
	})
}

// AsValueEntry is the lazy asValueEntry of MultiSetEntry.
func (x *MultiSetEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*MultiSetEntry) ProductPrefix() string    { return "MultiSetEntry" }
func (x *MultiSetEntry) ProductElements() []any { return []any{x.name, x.values} }

// UnprocessedModelEntry wraps a raw model value entry.
type UnprocessedModelEntry struct {
	entry        silver.ValueEntry
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewUnprocessedModelEntry constructs an UnprocessedModelEntry.
func NewUnprocessedModelEntry(entry silver.ValueEntry) *UnprocessedModelEntry {
	return &UnprocessedModelEntry{entry: entry}
}

func (*UnprocessedModelEntry) Is_ExtractedModelEntry()    {}
func (x *UnprocessedModelEntry) Entry() silver.ValueEntry { return x.entry }

// String is the lazy toString of UnprocessedModelEntry.
func (x *UnprocessedModelEntry) String() string {
	return x.toString.Get(func() string { return rt.Str(x.entry) })
}

// AsValueEntry is the lazy asValueEntry of UnprocessedModelEntry.
func (x *UnprocessedModelEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return x.entry })
}
func (*UnprocessedModelEntry) ProductPrefix() string    { return "UnprocessedModelEntry" }
func (x *UnprocessedModelEntry) ProductElements() []any { return []any{x.entry} }

// HeapEntry is the sealed trait of processed heap entries.
type HeapEntry interface {
	Is_HeapEntry()
	String() string
}

// ExtractedHeap is the processed heap representation.
type ExtractedHeap struct {
	entries []HeapEntry
}

// NewExtractedHeap constructs an ExtractedHeap.
func NewExtractedHeap(entries []HeapEntry) *ExtractedHeap { return &ExtractedHeap{entries: entries} }

func (x *ExtractedHeap) Entries() []HeapEntry   { return x.entries }
func (*ExtractedHeap) ProductPrefix() string    { return "ExtractedHeap" }
func (x *ExtractedHeap) ProductElements() []any { return []any{x.entries} }

// PredHeapEntry is a predicate heap entry; it is also an extracted model entry.
type PredHeapEntry struct {
	name         string
	args         []ExtractedModelEntry
	perm         rt.Option[*silver.Common_Rational]
	toString     rt.Lazy[string]
	asValueEntry rt.Lazy[silver.ValueEntry]
}

// NewPredHeapEntry constructs a PredHeapEntry (Scala default perm = None must be passed explicitly).
func NewPredHeapEntry(name string, args []ExtractedModelEntry, perm rt.Option[*silver.Common_Rational]) *PredHeapEntry {
	return &PredHeapEntry{name: name, args: args, perm: perm}
}

func (*PredHeapEntry) Is_HeapEntry()                              {}
func (*PredHeapEntry) Is_ExtractedModelEntry()                    {}
func (x *PredHeapEntry) Name() string                             { return x.name }
func (x *PredHeapEntry) Args() []ExtractedModelEntry              { return x.args }
func (x *PredHeapEntry) Perm() rt.Option[*silver.Common_Rational] { return x.perm }

// String is the lazy toString of PredHeapEntry.
func (x *PredHeapEntry) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("acc(%s(%s)), %s", x.name, converterJoin(x.args, ", "), converterRationalOrQ(x.perm))
	})
}

// AsValueEntry is the lazy asValueEntry of PredHeapEntry.
func (x *PredHeapEntry) AsValueEntry() silver.ValueEntry {
	return x.asValueEntry.Get(func() silver.ValueEntry { return silver.NewConstantEntry(x.name) })
}
func (*PredHeapEntry) ProductPrefix() string    { return "PredHeapEntry" }
func (x *PredHeapEntry) ProductElements() []any { return []any{x.name, x.args, x.perm} }

// FieldHeapEntry is a field heap entry.
type FieldHeapEntry struct {
	recv     *VarEntry
	field    string
	perm     rt.Option[*silver.Common_Rational]
	sort     Sort
	entry    ExtractedModelEntry
	toString rt.Lazy[string]
}

// NewFieldHeapEntry constructs a FieldHeapEntry.
func NewFieldHeapEntry(recv *VarEntry, field string, perm rt.Option[*silver.Common_Rational], sort Sort, entry ExtractedModelEntry) *FieldHeapEntry {
	return &FieldHeapEntry{recv: recv, field: field, perm: perm, sort: sort, entry: entry}
}

func (*FieldHeapEntry) Is_HeapEntry()                              {}
func (x *FieldHeapEntry) Recv() *VarEntry                          { return x.recv }
func (x *FieldHeapEntry) Field() string                            { return x.field }
func (x *FieldHeapEntry) Perm() rt.Option[*silver.Common_Rational] { return x.perm }
func (x *FieldHeapEntry) Sort() Sort                               { return x.sort }
func (x *FieldHeapEntry) Entry() ExtractedModelEntry               { return x.entry }

// String is the lazy toString of FieldHeapEntry.
func (x *FieldHeapEntry) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("acc(%s.%s), %s", x.recv.String(), x.field, converterRationalOrQ(x.perm))
	})
}
func (*FieldHeapEntry) ProductPrefix() string { return "FieldHeapEntry" }
func (x *FieldHeapEntry) ProductElements() []any {
	return []any{x.recv, x.field, x.perm, x.sort, x.entry}
}

// FVFEntry is a field-value-function heap entry.
type FVFEntry struct {
	fvf      ExtractedModelEntry
	field    string
	values   rt.Tuple2[rt.Map[*VarEntry, ExtractedModelEntry], ExtractedModelEntry]
	perms    rt.Tuple2[rt.Map[*VarEntry, rt.Option[*silver.Common_Rational]], rt.Option[*silver.Common_Rational]]
	sort     Sort
	toString rt.Lazy[string]
}

// NewFVFEntry constructs an FVFEntry.
func NewFVFEntry(fvf ExtractedModelEntry, field string,
	values rt.Tuple2[rt.Map[*VarEntry, ExtractedModelEntry], ExtractedModelEntry],
	perms rt.Tuple2[rt.Map[*VarEntry, rt.Option[*silver.Common_Rational]], rt.Option[*silver.Common_Rational]],
	sort Sort) *FVFEntry {
	return &FVFEntry{fvf: fvf, field: field, values: values, perms: perms, sort: sort}
}

func (*FVFEntry) Is_HeapEntry()              {}
func (x *FVFEntry) Fvf() ExtractedModelEntry { return x.fvf }
func (x *FVFEntry) Field() string            { return x.field }
func (x *FVFEntry) Values() rt.Tuple2[rt.Map[*VarEntry, ExtractedModelEntry], ExtractedModelEntry] {
	return x.values
}
func (x *FVFEntry) Perms() rt.Tuple2[rt.Map[*VarEntry, rt.Option[*silver.Common_Rational]], rt.Option[*silver.Common_Rational]] {
	return x.perms
}
func (x *FVFEntry) Sort() Sort { return x.sort }

// String is the lazy toString of FVFEntry.
func (x *FVFEntry) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("FVF_%s{%s , %s}", x.field, rt.Str(x.values), rt.Str(x.perms))
	})
}
func (*FVFEntry) ProductPrefix() string    { return "FVFEntry" }
func (x *FVFEntry) ProductElements() []any { return []any{x.fvf, x.field, x.values, x.perms, x.sort} }

// UnresolvedHeapEntry is a heap entry that could not be processed.
type UnresolvedHeapEntry struct {
	chunk    Chunk
	reason   string
	toString rt.Lazy[string]
}

// NewUnresolvedHeapEntry constructs an UnresolvedHeapEntry.
func NewUnresolvedHeapEntry(chunk Chunk, reason string) *UnresolvedHeapEntry {
	return &UnresolvedHeapEntry{chunk: chunk, reason: reason}
}

func (*UnresolvedHeapEntry) Is_HeapEntry()    {}
func (x *UnresolvedHeapEntry) Chunk() Chunk   { return x.chunk }
func (x *UnresolvedHeapEntry) Reason() string { return x.reason }

// String is the lazy toString of UnresolvedHeapEntry.
func (x *UnresolvedHeapEntry) String() string {
	return x.toString.Get(func() string {
		return fmt.Sprintf("%s (not further processed because: %s)", rt.Str(x.chunk), x.reason)
	})
}
func (*UnresolvedHeapEntry) ProductPrefix() string    { return "UnresolvedHeapEntry" }
func (x *UnresolvedHeapEntry) ProductElements() []any { return []any{x.chunk, x.reason} }

// DomainValueEntry is the entry for user defined domains.
// CAREFUL: the types are included in the domain name and do not correspond directly to the name of a DomainEntry
// rather they correspond to the valueName in the DomainEntry
type DomainValueEntry struct {
	domain string
	id     string
}

// NewDomainValueEntry constructs a DomainValueEntry.
func NewDomainValueEntry(domain string, id string) *DomainValueEntry {
	return &DomainValueEntry{domain: domain, id: id}
}

func (*DomainValueEntry) Is_ExtractedModelEntry() {}
func (x *DomainValueEntry) Domain() string        { return x.domain }
func (x *DomainValueEntry) Id() string            { return x.id }

// AsValueEntry is the asValueEntry of DomainValueEntry.
func (x *DomainValueEntry) AsValueEntry() silver.ValueEntry {
	return silver.NewConstantEntry(x.String())
}

// String is `${domain}_$id`.
func (x *DomainValueEntry) String() string { return fmt.Sprintf("%s_%s", x.domain, x.id) }

// GetDomainName is domain.takeWhile(_ != '[').
func (x *DomainValueEntry) GetDomainName() string {
	if i := strings.IndexByte(x.domain, '['); i >= 0 {
		return x.domain[:i]
	}
	return x.domain
}
func (*DomainValueEntry) ProductPrefix() string    { return "DomainValueEntry" }
func (x *DomainValueEntry) ProductElements() []any { return []any{x.domain, x.id} }

// ExtendedDomainValueEntry is the same as DomainValueEntry but with some information about functions defined on this
// domain and their corresponding result when using original as input for the function.
type ExtendedDomainValueEntry struct {
	original *DomainValueEntry
	info     rt.Map[*ExtractedFunction, ExtractedModelEntry]
}

// NewExtendedDomainValueEntry constructs an ExtendedDomainValueEntry.
func NewExtendedDomainValueEntry(original *DomainValueEntry, info rt.Map[*ExtractedFunction, ExtractedModelEntry]) *ExtendedDomainValueEntry {
	return &ExtendedDomainValueEntry{original: original, info: info}
}

func (*ExtendedDomainValueEntry) Is_ExtractedModelEntry()       {}
func (x *ExtendedDomainValueEntry) Original() *DomainValueEntry { return x.original }
func (x *ExtendedDomainValueEntry) Info() rt.Map[*ExtractedFunction, ExtractedModelEntry] {
	return x.info
}

// AsValueEntry is original.asValueEntry.
func (x *ExtendedDomainValueEntry) AsValueEntry() silver.ValueEntry { return x.original.AsValueEntry() }

// String is the toString of ExtendedDomainValueEntry.
func (x *ExtendedDomainValueEntry) String() string {
	parts := make([]string, 0)
	for _, kv := range x.info.Entries() {
		parts = append(parts, x.infoEntryToString(kv.F1, kv.F2))
	}
	return x.original.String() + " where " + "{\n\t" + strings.Join(parts, ";\n\t") + "\n\t}"
}

// infoEntryToString is the private infoEntryToString of ExtendedDomainValueEntry.
func (x *ExtendedDomainValueEntry) infoEntryToString(fn *ExtractedFunction, entry ExtractedModelEntry) string {
	// entry._2.toString.flatMap(y => y match { case '\n' => "\n\t"; case _ => y+:"" })
	return fn.fname + " = " + strings.ReplaceAll(entry.String(), "\n", "\n\t")
}
func (*ExtendedDomainValueEntry) ProductPrefix() string { return "ExtendedDomainValueEntry" }
func (x *ExtendedDomainValueEntry) ProductElements() []any {
	return []any{x.original, x.info}
}

// DomainEntry is a domain entry for specific types, can also be generic. It does not contain axioms.
//
// name is the domain name in viper; types are type instances or generic types; functions are the functions defined
// within the domain, not including functions that use this domain.
type DomainEntry struct {
	name      string
	types     []silver.Type
	functions []*ExtractedFunction
	valueName string
}

// NewDomainEntry constructs a DomainEntry and computes its valueName.
func NewDomainEntry(name string, types []silver.Type, functions []*ExtractedFunction) *DomainEntry {
	d := &DomainEntry{name: name, types: types, functions: functions}
	d.valueName = name + d.printTypes()
	return d
}

func (x *DomainEntry) Name() string                    { return x.name }
func (x *DomainEntry) Types() []silver.Type            { return x.types }
func (x *DomainEntry) Functions() []*ExtractedFunction { return x.functions }
func (x *DomainEntry) ValueName() string               { return x.valueName }

// String is the toString of DomainEntry.
func (x *DomainEntry) String() string {
	fns := make([]string, 0, len(x.functions))
	for _, f := range x.functions {
		fns = append(fns, f.String())
	}
	return fmt.Sprintf("domain %s{\n %s\n}", x.valueName, strings.Join(fns, "\n"))
}

func (x *DomainEntry) printTypes() string {
	if len(x.types) == 0 {
		return ""
	}
	parts := make([]string, 0, len(x.types))
	for _, t := range x.types {
		parts = append(parts, x.printType(t))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func (x *DomainEntry) printType(t silver.Type) string {
	if tv, ok := t.(*silver.TypeVar); ok {
		return tv.Name()
	}
	return rt.Str(t)
}
func (*DomainEntry) ProductPrefix() string    { return "DomainEntry" }
func (x *DomainEntry) ProductElements() []any { return []any{x.name, x.types, x.functions} }

// ExtractedFunction is a function used within or without domains.
// CAREFUL: it will not evaluate VarEntries this has to be done via the converter or Interpreter
// it checks the types naively, false positives will occur.
//
// fname is the function name without type parameter since they are concrete functions; argtypes are the types of the
// arguments; returnType is the return type; options maps arguments to the function value; dflt is the default value
// if the arguments are not contained in options.
type ExtractedFunction struct {
	fname      string
	argtypes   []Sort
	returnType Sort
	options    rt.Map[[]ExtractedModelEntry, ExtractedModelEntry]
	dflt       ExtractedModelEntry
}

// NewExtractedFunction constructs an ExtractedFunction.
func NewExtractedFunction(fname string, argtypes []Sort, returnType Sort,
	options rt.Map[[]ExtractedModelEntry, ExtractedModelEntry], dflt ExtractedModelEntry) *ExtractedFunction {
	return &ExtractedFunction{fname: fname, argtypes: argtypes, returnType: returnType, options: options, dflt: dflt}
}

func (f *ExtractedFunction) Fname() string    { return f.fname }
func (f *ExtractedFunction) Argtypes() []Sort { return f.argtypes }
func (f *ExtractedFunction) ReturnType() Sort { return f.returnType }
func (f *ExtractedFunction) Options() rt.Map[[]ExtractedModelEntry, ExtractedModelEntry] {
	return f.options
}
func (f *ExtractedFunction) Default() ExtractedModelEntry { return f.dflt }

// Apply applies the function to args: Right for a full application, Left for a partial one.
func (f *ExtractedFunction) Apply(args []ExtractedModelEntry) rt.Either[*ExtractedFunction, ExtractedModelEntry] {
	n := len(args)
	arglength := len(f.argtypes)
	if n == arglength { // full application
		if f.Typecheck(args, f.argtypes) {
			return rt.Right[*ExtractedFunction](f.options.GetOrElse(args, func() ExtractedModelEntry { return f.dflt }))
		}
		panic(rt.NewIllegalArgumentException("false types: required " + rt.Str(f.argtypes) + " but got: " + rt.Str(args)))
	}
	if n < arglength {
		subtypes := f.argtypes[:n]
		rest := f.argtypes[n:]
		if f.Typecheck(args, subtypes) {
			// return new function with the first n elements applied
			name := fmt.Sprintf("%s_%d", f.fname, arglength-n)
			simplified := rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry]()
			for _, kv := range f.options.Entries() {
				if converterSeqEqual(kv.F1[:n], args) { // map to simpler function
					simplified = simplified.Updated(kv.F1[n:], kv.F2)
				}
			}
			return rt.Left[*ExtractedFunction, ExtractedModelEntry](
				NewExtractedFunction(name, rest, f.returnType, simplified, f.dflt))
		}
		panic(rt.NewIllegalArgumentException("false types for partial application: required " + rt.Str(subtypes) + " but got: " + rt.Str(args)))
	}
	panic(rt.NewIllegalArgumentException("to many arguments for function: " + f.fname))
}

// Image is options.values.toSeq :+ default.
func (f *ExtractedFunction) Image() []ExtractedModelEntry {
	out := append([]ExtractedModelEntry{}, f.options.Values()...)
	return append(out, f.dflt)
}

// String is the toString of ExtractedFunction.
func (f *ExtractedFunction) String() string {
	if f.options.NonEmpty() {
		lines := make([]string, 0)
		for _, kv := range f.options.Entries() {
			lines = append(lines, "    "+converterJoin(kv.F1, " ")+" -> "+kv.F2.String())
		}
		return f.fname + rt.MkString(f.argtypes, "(", ",", ")") + ":" + rt.Str(f.returnType) + "{\n" +
			strings.Join(lines, "\n") + "\n    else -> " + f.dflt.String() + "\n}"
	}
	return f.fname + "{\n    " + f.dflt.String() + "\n}"
}

// Typecheck checks the entries against the sorts pairwise (zip, so the shorter length counts).
func (f *ExtractedFunction) Typecheck(is []ExtractedModelEntry, should []Sort) bool {
	n := len(is)
	if len(should) < n {
		n = len(should)
	}
	for i := 0; i < n; i++ {
		if !f.Typecheck2(is[i], should[i]) {
			return false
		}
	}
	return true
}

// Typecheck2 checks a single entry against a sort; the match is exhaustive as in Scala (MatchError otherwise).
func (f *ExtractedFunction) Typecheck2(is ExtractedModelEntry, should Sort) bool {
	switch x := is.(type) {
	case *LitIntEntry:
		return should == Int
	case *LitBoolEntry:
		return should == Bool
	case *LitPermEntry:
		return should == Perm
	case *RefEntry, *NullRefEntry, *RecursiveRefEntry:
		return should == Ref
	case *VarEntry:
		return rt.Equal(should, x.Sort())
	case *OtherEntry:
		return false
	case *SeqEntry:
		s, ok := should.(*Seq)
		if !ok {
			return false
		}
		if len(x.values) == 0 {
			return true
		}
		return f.Typecheck2(x.values[0], s.ElementsSort())
	case *UnprocessedModelEntry:
		return false
	case *DomainValueEntry:
		return rt.Str(should) == x.domain
	case *ExtendedDomainValueEntry:
		return f.Typecheck2(x.original, should)
	default:
		panic(rt.NewMatchError(is))
	}
}
func (*ExtractedFunction) ProductPrefix() string { return "ExtractedFunction" }
func (f *ExtractedFunction) ProductElements() []any {
	return []any{f.fname, f.argtypes, f.returnType, f.options, f.dflt}
}

// ConverterObjT is the companion object of Converter.
type ConverterObjT struct {
	termconverter   rt.Lazy[TermConverter[string, string, string]]
	symbolConverter rt.Lazy[SymbolConverter]
	snapUnitId      rt.Lazy[string]
	nullRefId       rt.Lazy[string]
}

// ConverterObj is the singleton of ConverterObjT.
var ConverterObj = &ConverterObjT{}

// Termconverter is the lazy val termconverter: TermConverter[String, String, String].
func (o *ConverterObjT) Termconverter() TermConverter[string, string, string] {
	return o.termconverter.Get(func() TermConverter[string, string, string] {
		conv := NewTermToSMTLib2Converter()
		conv.Start()
		return conv
	})
}

// SymbolConverter is the lazy val symbolConverter: SymbolConverter.
func (o *ConverterObjT) SymbolConverter() SymbolConverter {
	return o.symbolConverter.Get(func() SymbolConverter {
		return NewDefaultSymbolConverter()
	})
}

// SnapUnitId is the lazy val snapUnitId: String = termconverter.convert(Unit).
func (o *ConverterObjT) SnapUnitId() string {
	return o.snapUnitId.Get(func() string {
		return o.Termconverter().Convert(UnitObj)
	})
}

// NullRefId is the lazy val nullRefId: String = termconverter.convert(Null).
func (o *ConverterObjT) NullRefId() string {
	return o.nullRefId.Get(func() string {
		return o.Termconverter().Convert(NullObj)
	})
}

// GetFunctionValue is Converter.getFunctionValue.
func (o *ConverterObjT) GetFunctionValue(model *silver.Model, fname string, args []silver.ValueEntry, toSort Sort) ExtractedModelEntry {
	entry := model.Entries().Get(fname)
	if op, ok := entry.Unpack(); ok {
		switch m := op.(type) {
		case *silver.MapEntry:
			opts := m.Options().GetOrElse(args, func() silver.ValueEntry { return m.Default() })
			return o.GetConstantEntry(toSort, opts)
		case silver.ModelEntry:
			return o.GetConstantEntry(toSort, m)
		}
	}
	return NewOtherEntry(fname, "function not found in model")
}

// GetConstantEntry is Converter.getConstantEntry.
func (o *ConverterObjT) GetConstantEntry(s Sort, m silver.ModelEntry) ExtractedModelEntry {
	// unspecified case if z3 is called with option "model.partial=true"
	if ce, ok := m.(*silver.ConstantEntry); ok && ce.Value() == "#unspecified" {
		return NewOtherEntry("#unspecified", "default case")
	}
	switch s := s.(type) {
	case *RefT:
		return NewVarEntry(rt.Str(m), Ref)
	case *IntT:
		switch c := m.(type) {
		case *silver.ConstantEntry:
			return NewLitIntEntry(converterBigInt(c.Value()))
		case *silver.ApplicationEntry:
			// this is needed because negative integers are stored as ApplicationEntries
			res := o.GetConstantEntry(s, c.Arguments()[0])
			if li, ok := res.(*LitIntEntry); ok && c.Name() == "-" {
				return NewLitIntEntry(new(big.Int).Neg(li.value))
			}
			return NewOtherEntry(rt.Str(m), "not an integer literal")
		default:
			return NewOtherEntry(rt.Str(m), "not an integer literal")
		}
	case *BoolT:
		switch c := m.(type) {
		case *silver.ConstantEntry:
			switch c.Value() {
			case "true":
				return NewLitBoolEntry(true)
			case "false":
				return NewLitBoolEntry(false)
			case "0": // this is kind of hacky but there is some strangeness happening...
				return NewLitBoolEntry(false)
			case "1":
				return NewLitBoolEntry(true)
			}
			return NewOtherEntry(rt.Str(m), "not a boolean literal")
		case *silver.ApplicationEntry:
			// sometimes bools are represented by application("=", application("var",0))
			return o.GetConstantEntry(s, c.Arguments()[0])
		default:
			return NewOtherEntry(rt.Str(m), "not a boolean literal")
		}
	case *Seq, *Set:
		// | sorts.Map(_)
		// | sorts.Multiset(_)
		// entry will be resolved on demand, i.e. when calling `extractVal` in the converter
		// thus, we avoid dealing with recursive Refs and avoid evaluation functions at this stage
		return NewVarEntry(rt.Str(m), s)
	case *PermT:
		switch c := m.(type) {
		case *silver.ConstantEntry:
			x := converterDouble(c.Value())
			var rational *silver.Common_Rational
			switch x {
			case 0.0:
				rational = silver.Common_RationalObj.Zero()
			case 1.0:
				rational = silver.Common_RationalObj.One()
			default:
				intVal := converterDoubleToInt(x)
				decimal := x - float64(intVal)
				rational = silver.Common_RationalObj.Apply(big.NewInt(int64(intVal)), big.NewInt(1)).
					Plus(silver.Common_RationalObj.Apply(big.NewInt(1), big.NewInt(int64(converterDoubleToInt(1/decimal)))))
			}
			return NewLitPermEntry(rational)
		case *silver.ApplicationEntry:
			res := o.GetConstantEntry(s, c.Arguments()[0])
			switch r := res.(type) {
			case *LitPermEntry:
				if c.Name() == "-" {
					return NewLitPermEntry(r.value.Unary_Minus())
				}
			}
			if c.Name() == "/" {
				x := o.GetConstantEntry(s, c.Arguments()[0])
				y := o.GetConstantEntry(s, c.Arguments()[1])
				if lx, ok := x.(*LitPermEntry); ok {
					if ly, ok := y.(*LitPermEntry); ok {
						return NewLitPermEntry(lx.value.Div(ly.value))
					}
				}
				return NewOtherEntry(rt.Str(m), "not a permission literal div")
			}
			return NewOtherEntry(rt.Str(m), "not a permission literal")
		default:
			return NewOtherEntry(rt.Str(m), "not a permission literal")
		}
	case *UserSort:
		switch c := m.(type) {
		// TODO: remove this string-based operation
		case *silver.ConstantEntry:
			parts := converterScalaSplit(c.Value(), "!")
			if len(parts) == 0 {
				panic(rt.NewNoSuchElementException("last of empty array"))
			}
			return NewDomainValueEntry(rt.Str(s.Id()), parts[len(parts)-1])
		default:
			return NewOtherEntry(rt.Str(s.Id()), "not a constant entry---")
		}
	// ISSUE: snap types are translated to domain sorts
	/* case sorts.Snap =>
	   m match {
	     case ConstantEntry(value) => DomainValueEntry(value, s.toString()) // we just make a snap domain i guess
	     case ApplicationEntry(name, args) => OtherEntry(s.toString(), s"app$name $args snap not a constant")
	     case MapEntry(o, d) => OtherEntry(s.toString(), s"map snap not a constant")
	     case _ => OtherEntry(s.toString(), s"snap not a constant")
	   } */
	default:
		switch e := m.(type) {
		case silver.ValueEntry:
			return NewUnprocessedModelEntry(e)
		case *silver.MapEntry:
			return NewOtherEntry(rt.Str(e), "MapEntry instead of Constant")
		}
	}
	panic(rt.NewMatchError(m))
}

// EvaluateTerm evaluates a Silicon term against the given SMT model. env binds (quantified)
// variables to already-evaluated values, which is used e.g. to evaluate a quantified chunk's
// permission and value terms for a concrete receiver. This is the single term-evaluation facility used by the
// counterexample machinery; it handles snapshots, function applications, boolean connectives,
// comparisons, collection membership, and permission arithmetic.
// The Scala default env = Map.empty is passed explicitly.
func (o *ConverterObjT) EvaluateTerm(term Term, model *silver.Model, env rt.Map[*Var, ExtractedModelEntry]) ExtractedModelEntry {
	switch t := term.(type) {
	case *UnitObjT:
		return NewUnprocessedModelEntry(silver.NewConstantEntry(o.SnapUnitId()))
	case *IntLiteral:
		return NewLitIntEntry(t.N())
	case BooleanLiteral:
		return NewLitBoolEntry(t.Value())
	case *NullObjT:
		// With a partial model (model.partial), the null entry may be absent; fall back to the id.
		return NewVarEntry(model.Entries().Get(o.NullRefId()).Map(func(x silver.ModelEntry) string { return rt.Str(x) }).
			GetOrElse(func() string { return o.NullRefId() }), Ref)
	case *Var:
		if e, ok := env.Lookup(t); ok {
			return e
		}
		key := rt.Str(term)
		entry := model.Entries().Get(key)
		if e, ok := entry.Unpack(); ok {
			return o.GetConstantEntry(t.Sort(), e)
		}
		return NewOtherEntry(rt.Str(term), "variable not found in model")
	case *App:
		// TODO: replace these String literals generated by other parts of silicon
		// once they are directly available (e.g. from TermToSMTLib2Converter)
		// also in several other places
		fname := fmt.Sprintf("%s%%limited", rt.Str(t.Applicable().Id()))
		if !model.Entries().Contains(fname) {
			fname = rt.Str(t.Applicable().Id())
			if !model.Entries().Contains(fname) {
				fname = strings.NewReplacer("[", "<", "]", ">").Replace(fname)
			}
		}
		toSort := t.Applicable().ResultSort()
		argEntries := make([]ExtractedModelEntry, 0, len(t.Args()))
		for _, a := range t.Args() {
			argEntries = append(argEntries, o.EvaluateTerm(a, model, env))
		}
		argsFinal := make([]silver.ValueEntry, 0, len(argEntries))
		for _, ae := range argEntries {
			if u, ok := ae.(*UnprocessedModelEntry); ok {
				argsFinal = append(argsFinal, u.Entry())
			} else {
				argsFinal = append(argsFinal, silver.NewConstantEntry(rt.Str(ae)))
			}
		}
		return o.GetFunctionValue(model, fname, argsFinal, toSort)
	case *Combine:
		p0Eval := o.EvaluateTerm(t.P0(), model, env).AsValueEntry()
		p1Eval := o.EvaluateTerm(t.P1(), model, env).AsValueEntry()
		entry := silver.NewApplicationEntry("$Snap.combine", []silver.ValueEntry{p0Eval, p1Eval})
		return NewUnprocessedModelEntry(entry)
	case *First:
		sub := o.EvaluateTerm(t.P(), model, env)
		if u, ok := sub.(*UnprocessedModelEntry); ok {
			if app, ok := u.Entry().(*silver.ApplicationEntry); ok {
				if app.Name() == "$Snap.combine" {
					return NewUnprocessedModelEntry(app.Arguments()[0])
				}
				return NewOtherEntry(fmt.Sprintf("First(%s)", rt.Str(t.P())), "unapplicable")
			}
		}
		if oe, ok := sub.(*OtherEntry); ok {
			return NewOtherEntry(fmt.Sprintf("First(%s)", oe.value), "unapplicable")
		}
		return NewOtherEntry(fmt.Sprintf("First(%s)", rt.Str(sub)), "unapplicable")
	case *Second:
		sub := o.EvaluateTerm(t.P(), model, env)
		if u, ok := sub.(*UnprocessedModelEntry); ok {
			if app, ok := u.Entry().(*silver.ApplicationEntry); ok {
				if app.Name() == "$Snap.combine" {
					return NewUnprocessedModelEntry(app.Arguments()[1])
				}
				return NewOtherEntry(fmt.Sprintf("Second(%s})", rt.Str(t.P())), "unapplicable")
			}
		}
		if oe, ok := sub.(*OtherEntry); ok {
			return NewOtherEntry(fmt.Sprintf("Second(%s)%s", oe.value, oe.problem), "unapplicable")
		}
		return NewOtherEntry(fmt.Sprintf("Second(%s)", rt.Str(sub)), "unapplicable")
	case *SortWrapper:
		sub := o.EvaluateTerm(t.T(), model, env)
		fromSortName := o.Termconverter().Convert2(t.T().Sort())
		toSortName := o.Termconverter().Convert2(t.To())
		fname := fmt.Sprintf("$SortWrappers.%sTo%s", fromSortName, toSortName)
		if u, ok := sub.(*UnprocessedModelEntry); ok {
			return o.GetFunctionValue(model, fname, []silver.ValueEntry{u.Entry()}, t.To())
		}
		if oe, ok := sub.(*OtherEntry); ok {
			return NewOtherEntry(fmt.Sprintf("SortWrapper(%s)", oe.value), "unapplicable")
		}
		return NewOtherEntry(fmt.Sprintf("SortWrapper(%s)", rt.Str(t.T())), "unapplicable")
	case *PredicateLookup:
		lookupFuncName := fmt.Sprintf("$PSF.lookup_%s", t.Predname())
		snap := ToSnapTree.Apply(t.Args())
		snapVal := o.EvaluateTerm(snap, model, env).AsValueEntry()
		psfVal := o.EvaluateTerm(t.Psf(), model, env).AsValueEntry()
		arg := []silver.ValueEntry{psfVal, snapVal}
		return o.GetFunctionValue(model, lookupFuncName, arg, Snap)
	case *Lookup:
		var toSort Sort
		if fvfSort, ok := t.Fvf().Sort().(*FieldValueFunction); ok {
			toSort = fvfSort.CodomainSort()
		} else {
			toSort = Snap
		}
		fvfVal := o.EvaluateTerm(t.Fvf(), model, env).AsValueEntry()
		atVal := o.EvaluateTerm(t.At(), model, env).AsValueEntry()
		return o.GetFunctionValue(model, fmt.Sprintf("$FVF.lookup_%s", t.Field()), []silver.ValueEntry{fvfVal, atVal}, toSort)
	case *SeqLength:
		return o.GetFunctionValue(model, "Seq_length", []silver.ValueEntry{o.EvaluateTerm(t.P(), model, env).AsValueEntry()}, Int)
	case *SetIn:
		return o.GetFunctionValue(model, "Set_in", []silver.ValueEntry{o.EvaluateTerm(t.P0(), model, env).AsValueEntry(), o.EvaluateTerm(t.P1(), model, env).AsValueEntry()}, Bool)
	case *Ite:
		switch c := o.EvaluateTerm(t.T0(), model, env).(type) {
		case *LitBoolEntry:
			if c.value {
				return o.EvaluateTerm(t.T1(), model, env)
			}
			return o.EvaluateTerm(t.T2(), model, env)
		default:
			return NewOtherEntry(rt.Str(term), "condition not evaluable")
		}
	case *Not:
		e := o.EvaluateTerm(t.P(), model, env)
		if b, ok := e.(*LitBoolEntry); ok {
			return NewLitBoolEntry(!b.value)
		}
		return NewOtherEntry(rt.Str(term), "not evaluable")
	case *And:
		rs := make([]ExtractedModelEntry, 0, len(t.Ts()))
		for _, t0 := range t.Ts() {
			rs = append(rs, o.EvaluateTerm(t0, model, env))
		}
		for _, r := range rs {
			if b, ok := r.(*LitBoolEntry); ok && !b.value {
				return NewLitBoolEntry(false)
			}
		}
		allTrue := true
		for _, r := range rs {
			if b, ok := r.(*LitBoolEntry); !ok || !b.value {
				allTrue = false
				break
			}
		}
		if allTrue {
			return NewLitBoolEntry(true)
		}
		return NewOtherEntry(rt.Str(term), "not evaluable")
	case *Or:
		rs := make([]ExtractedModelEntry, 0, len(t.Ts()))
		for _, t0 := range t.Ts() {
			rs = append(rs, o.EvaluateTerm(t0, model, env))
		}
		for _, r := range rs {
			if b, ok := r.(*LitBoolEntry); ok && b.value {
				return NewLitBoolEntry(true)
			}
		}
		allFalse := true
		for _, r := range rs {
			if b, ok := r.(*LitBoolEntry); !ok || b.value {
				allFalse = false
				break
			}
		}
		if allFalse {
			return NewLitBoolEntry(false)
		}
		return NewOtherEntry(rt.Str(term), "not evaluable")
	case *AtMost:
		return o.intComparison(t.P0(), t.P1(), model, env, func(a, b *big.Int) bool { return a.Cmp(b) <= 0 })
	case *AtLeast:
		return o.intComparison(t.P0(), t.P1(), model, env, func(a, b *big.Int) bool { return a.Cmp(b) >= 0 })
	case *Less:
		return o.intComparison(t.P0(), t.P1(), model, env, func(a, b *big.Int) bool { return a.Cmp(b) < 0 })
	case *Greater:
		return o.intComparison(t.P0(), t.P1(), model, env, func(a, b *big.Int) bool { return a.Cmp(b) > 0 })
	case *BuiltinEquals:
		e0 := o.EvaluateTerm(t.P0(), model, env)
		e1 := o.EvaluateTerm(t.P1(), model, env)
		_, o0 := e0.(*OtherEntry)
		_, o1 := e1.(*OtherEntry)
		if o0 || o1 {
			return NewOtherEntry(rt.Str(term), "not evaluable")
		}
		return NewLitBoolEntry(rt.Str(e0) == rt.Str(e1))
	case *NoPermT:
		return NewLitPermEntry(silver.Common_RationalObj.Zero())
	case *FullPermT:
		return NewLitPermEntry(silver.Common_RationalObj.One())
	case *FractionPermLiteral:
		return NewLitPermEntry(silver.Common_RationalObj.Apply(t.Literal().Numerator(), t.Literal().Denominator()))
	case *FractionPerm:
		e0 := o.EvaluateTerm(t.N(), model, env)
		e1 := o.EvaluateTerm(t.D(), model, env)
		n, okn := e0.(*LitIntEntry)
		d, okd := e1.(*LitIntEntry)
		if okn && okd && d.value.Sign() != 0 {
			return NewLitPermEntry(silver.Common_RationalObj.Apply(n.value, d.value))
		}
		return NewOtherEntry(rt.Str(term), "not evaluable")
	case *PermPlus:
		return o.permArithmetic(t.P0(), t.P1(), model, env, func(a, b *silver.Common_Rational) *silver.Common_Rational { return a.Plus(b) })
	case *PermMinus:
		return o.permArithmetic(t.P0(), t.P1(), model, env, func(a, b *silver.Common_Rational) *silver.Common_Rational { return a.Minus(b) })
	case *PermTimes:
		return o.permArithmetic(t.P0(), t.P1(), model, env, func(a, b *silver.Common_Rational) *silver.Common_Rational { return a.Times(b) })
	case *PermMin:
		return o.permArithmetic(t.P0(), t.P1(), model, env, func(a, b *silver.Common_Rational) *silver.Common_Rational {
			if a.Lt(b) {
				return a
			}
			return b
		})
	// Integer arithmetic. Div/Mod follow the SMT-LIB `div`/`mod` (Euclidean) semantics that
	// Silicon translates them to, so the results agree with the solver's model.
	case *Plus:
		return o.intArithmetic(t.P0(), t.P1(), model, env, func(a, b *big.Int) *big.Int { return new(big.Int).Add(a, b) })
	case *Minus:
		return o.intArithmetic(t.P0(), t.P1(), model, env, func(a, b *big.Int) *big.Int { return new(big.Int).Sub(a, b) })
	case *Times:
		return o.intArithmetic(t.P0(), t.P1(), model, env, func(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) })
	case *Div:
		return o.intDivMod(t.P0(), t.P1(), model, env, o.euclideanDiv)
	case *Mod:
		return o.intDivMod(t.P0(), t.P1(), model, env, o.euclideanMod)
	// Multiset containment: `e in ms` is the count of `e` in `ms`.
	case *MultisetCount:
		return o.GetFunctionValue(model, "Multiset_count",
			[]silver.ValueEntry{o.EvaluateTerm(t.P0(), model, env).AsValueEntry(), o.EvaluateTerm(t.P1(), model, env).AsValueEntry()}, Int)
	// Map operations. `r in domain(m)` desugars to SetIn(r, MapDomain(m)), so evaluating the
	// domain to its set value lets the existing SetIn case take over.
	case *MapDomain:
		return o.GetFunctionValue(model, "Map_domain", []silver.ValueEntry{o.EvaluateTerm(t.P(), model, env).AsValueEntry()}, t.Sort())
	case *MapLookup:
		return o.GetFunctionValue(model, "Map_apply",
			[]silver.ValueEntry{o.EvaluateTerm(t.Base(), model, env).AsValueEntry(), o.EvaluateTerm(t.Key(), model, env).AsValueEntry()}, t.Sort())
	case *MapCardinality:
		return o.GetFunctionValue(model, "Map_card", []silver.ValueEntry{o.EvaluateTerm(t.P(), model, env).AsValueEntry()}, Int)
	default:
		return NewOtherEntry(rt.Str(term), "unhandled")
	}
}

// euclideanMod is the private euclideanMod of Converter.
func (o *ConverterObjT) euclideanMod(a *big.Int, b *big.Int) *big.Int {
	r := new(big.Int).Rem(a, b)
	if r.Sign() < 0 {
		return new(big.Int).Add(r, new(big.Int).Abs(b))
	}
	return r
}

// euclideanDiv is the private euclideanDiv of Converter.
func (o *ConverterObjT) euclideanDiv(a *big.Int, b *big.Int) *big.Int {
	return new(big.Int).Quo(new(big.Int).Sub(a, o.euclideanMod(a, b)), b)
}

// intArithmetic is the private intArithmetic of Converter.
func (o *ConverterObjT) intArithmetic(t0 Term, t1 Term, model *silver.Model, env rt.Map[*Var, ExtractedModelEntry], op func(a, b *big.Int) *big.Int) ExtractedModelEntry {
	e0 := o.EvaluateTerm(t0, model, env)
	e1 := o.EvaluateTerm(t1, model, env)
	a, oka := e0.(*LitIntEntry)
	b, okb := e1.(*LitIntEntry)
	if oka && okb {
		return NewLitIntEntry(op(a.value, b.value))
	}
	return NewOtherEntry(fmt.Sprintf("integer arithmetic on %s and %s", rt.Str(t0), rt.Str(t1)), "not evaluable")
}

// intDivMod is the private intDivMod of Converter.
func (o *ConverterObjT) intDivMod(t0 Term, t1 Term, model *silver.Model, env rt.Map[*Var, ExtractedModelEntry], op func(a, b *big.Int) *big.Int) ExtractedModelEntry {
	e0 := o.EvaluateTerm(t0, model, env)
	e1 := o.EvaluateTerm(t1, model, env)
	_, oka := e0.(*LitIntEntry)
	b, okb := e1.(*LitIntEntry)
	if oka && okb && b.value.Sign() == 0 {
		return NewOtherEntry(fmt.Sprintf("division of %s by zero", rt.Str(t0)), "not evaluable")
	}
	a, oka2 := e0.(*LitIntEntry)
	if oka2 && okb {
		return NewLitIntEntry(op(a.value, b.value))
	}
	return NewOtherEntry(fmt.Sprintf("division of %s by %s", rt.Str(t0), rt.Str(t1)), "not evaluable")
}

// intComparison is the private intComparison of Converter.
func (o *ConverterObjT) intComparison(t0 Term, t1 Term, model *silver.Model, env rt.Map[*Var, ExtractedModelEntry], op func(a, b *big.Int) bool) ExtractedModelEntry {
	e0 := o.EvaluateTerm(t0, model, env)
	e1 := o.EvaluateTerm(t1, model, env)
	a, oka := e0.(*LitIntEntry)
	b, okb := e1.(*LitIntEntry)
	if oka && okb {
		return NewLitBoolEntry(op(a.value, b.value))
	}
	return NewOtherEntry(fmt.Sprintf("comparison of %s and %s", rt.Str(t0), rt.Str(t1)), "not evaluable")
}

// permArithmetic is the private permArithmetic of Converter.
func (o *ConverterObjT) permArithmetic(t0 Term, t1 Term, model *silver.Model, env rt.Map[*Var, ExtractedModelEntry], op func(a, b *silver.Common_Rational) *silver.Common_Rational) ExtractedModelEntry {
	e0 := o.EvaluateTerm(t0, model, env)
	e1 := o.EvaluateTerm(t1, model, env)
	a, oka := e0.(*LitPermEntry)
	b, okb := e1.(*LitPermEntry)
	if oka && okb {
		return NewLitPermEntry(op(a.value, b.value))
	}
	return NewOtherEntry(fmt.Sprintf("permission arithmetic on %s and %s", rt.Str(t0), rt.Str(t1)), "not evaluable")
}

// ExtractHeap is Converter.extractHeap.
func (o *ConverterObjT) ExtractHeap(h []Chunk, model *silver.Model) *ExtractedHeap {
	entries := make([]HeapEntry, 0)
	for _, ch := range h {
		switch c := ch.(type) {
		case *BasicChunk:
			if c.ResourceID() == FieldID {
				entry := o.ExtractField(c, model)
				entries = rt.Append(entries, entry)
			} else if c.ResourceID() == PredicateID {
				entry := o.ExtractPredicate(c, model)
				entries = rt.Append(entries, entry)
			} else {
				entries = rt.Append[HeapEntry](entries, NewUnresolvedHeapEntry(ch, "Magic Wands not supported"))
			}
		case *QuantifiedFieldChunk:
			entry := c.SnapshotMap()
			fvf := o.EvaluateTerm(entry, model, rt.EmptyMap[*Var, ExtractedModelEntry]())
			fieldname := c.Id().(*BasicChunkIdentifier).Name()

			func() { // many things can go wrong but if they do, we cannot infer anything anyways
				defer func() { _ = recover() }()
				recvsort := c.SingletonRcvr().Get().Sort()
				receivers := make([]*VarEntry, 0, 11)
				for x := 0; x <= 10; x++ {
					receivers = append(receivers, NewVarEntry(fmt.Sprintf("$Ref!val!%d", x), recvsort))
				}
				recv := NewVarEntry("$Ref!val!0", Ref)
				fieldsort := c.Fvf().Sort().(*FieldValueFunction).CodomainSort()
				permission := o.GetFunctionValue(model, fmt.Sprintf("$FVF.perm_%s", fieldname),
					[]silver.ValueEntry{fvf.AsValueEntry(), recv.AsValueEntry()}, Perm)
				values := make([]ExtractedModelEntry, 0, len(receivers))
				for _, x := range receivers {
					values = append(values, o.GetFunctionValue(model, fmt.Sprintf("$FVF.lookup_%s", fieldname),
						[]silver.ValueEntry{fvf.AsValueEntry(), x.AsValueEntry()}, fieldsort))
				}
				for i, v := range values {
					entries = rt.Append[HeapEntry](entries, NewFieldHeapEntry(receivers[i], fieldname,
						rt.Some(permission.(*LitPermEntry).value), fieldsort, v))
				}
			}()
		case *QuantifiedPredicateChunk:
			// it seems that sometimes QPs do occur but not deterministically... :)
		default:
			entries = rt.Append[HeapEntry](entries, NewUnresolvedHeapEntry(ch, "Non-basic chunks not supported"))
		}
	}
	return NewExtractedHeap(entries)
}

// ExtractField is Converter.extractField.
func (o *ConverterObjT) ExtractField(chunk *BasicChunk, model *silver.Model) HeapEntry {
	fieldname := chunk.Id().(*BasicChunkIdentifier).Name()
	recv := o.EvaluateTerm(chunk.Args()[0], model, rt.EmptyMap[*Var, ExtractedModelEntry]())
	var recvVar *VarEntry
	recvIsVar := false
	if v, ok := recv.(*VarEntry); ok {
		recvVar = v
		recvIsVar = true
	}
	// this should always be of type VarEntry

	var perm rt.Option[*silver.Common_Rational] = rt.None[*silver.Common_Rational]()
	if p, ok := chunk.Perm().(PermLiteral); ok {
		perm = rt.Some(p.Literal())
	}
	// if there are other types of values for permissions they should be added here
	value := o.EvaluateTerm(chunk.Snap(), model, rt.EmptyMap[*Var, ExtractedModelEntry]())
	if recvIsVar {
		return NewFieldHeapEntry(recvVar, fieldname, perm, chunk.Snap().Sort(), value)
	}
	return NewUnresolvedHeapEntry(chunk,
		"the receiver term is not a variable (unexpected)")
}

// ExtractPredicate is Converter.extractPredicate.
func (o *ConverterObjT) ExtractPredicate(chunk *BasicChunk, model *silver.Model) HeapEntry {
	// this might be too simple for some cases but for prusti to tell if some
	// variable is part of a class it should be good enough
	// not really sure if the snap value should be added, seems to be same as one of
	// the args in most cases.
	argsEval := make([]ExtractedModelEntry, 0, len(chunk.Args()))
	for _, x := range chunk.Args() {
		argsEval = append(argsEval, o.EvaluateTerm(x, model, rt.EmptyMap[*Var, ExtractedModelEntry]()))
	}
	perm := o.EvalPerm(chunk.Perm(), model)
	return NewPredHeapEntry(rt.Str(chunk.Id()), argsEval, perm)
}

// EvalPerm is Converter.evalPerm.
func (o *ConverterObjT) EvalPerm(value Term, model *silver.Model) rt.Option[*silver.Common_Rational] {
	switch v := value.(type) {
	case *Var:
		switch e := o.EvaluateTerm(value, model, rt.EmptyMap[*Var, ExtractedModelEntry]()).(type) {
		case *LitPermEntry:
			return rt.Some(e.value)
		default:
			return rt.None[*silver.Common_Rational]()
		}
	case *App:
		return rt.None[*silver.Common_Rational]()
	case *NoPermT:
		return rt.Some(silver.Common_RationalObj.Zero())
	case *FullPermT:
		return rt.Some(silver.Common_RationalObj.One())
	case *FractionPermLiteral:
		return rt.Some(v.Literal())
	case *FractionPerm:
		return rt.None[*silver.Common_Rational]()
	case *IsValidPermVal:
		return rt.None[*silver.Common_Rational]()
	case *IsReadPermVar:
		return rt.None[*silver.Common_Rational]()
	case *PermTimes:
		return o.EvalPerm(v.P0(), model).FlatMap(func(x *silver.Common_Rational) rt.Option[*silver.Common_Rational] {
			return o.EvalPerm(v.P1(), model).Map(func(y *silver.Common_Rational) *silver.Common_Rational { return x.Times(y) })
		})
	case *IntPermTimes:
		return o.EvalPerm(v.P0(), model).FlatMap(func(x *silver.Common_Rational) rt.Option[*silver.Common_Rational] {
			return o.EvalPerm(v.P1(), model).Map(func(y *silver.Common_Rational) *silver.Common_Rational { return x.Times(y) })
		})
	case *PermIntDiv:
		return o.EvalPerm(v.P0(), model).FlatMap(func(x *silver.Common_Rational) rt.Option[*silver.Common_Rational] {
			return o.EvalPerm(v.P1(), model).Map(func(y *silver.Common_Rational) *silver.Common_Rational { return x.Div(y) })
		})
	case *PermPlus:
		return o.EvalPerm(v.P0(), model).FlatMap(func(x *silver.Common_Rational) rt.Option[*silver.Common_Rational] {
			return o.EvalPerm(v.P1(), model).Map(func(y *silver.Common_Rational) *silver.Common_Rational { return x.Plus(y) })
		})
	case *PermMinus:
		return o.EvalPerm(v.P0(), model).FlatMap(func(x *silver.Common_Rational) rt.Option[*silver.Common_Rational] {
			return o.EvalPerm(v.P1(), model).Map(func(y *silver.Common_Rational) *silver.Common_Rational { return x.Minus(y) })
		})
	case *PermLess:
		return rt.None[*silver.Common_Rational]()
	case *PermAtMost:
		return rt.None[*silver.Common_Rational]()
	case *PermMin:
		return rt.None[*silver.Common_Rational]()
	default:
		return rt.None[*silver.Common_Rational]()
	}
}

// Converter is the case class that turns a prover model into extracted heaps and models.
type Converter struct {
	model    *silver.Model
	store    Store
	heap     []Chunk
	oldHeaps rt.Map[string, Heap]
	program  *silver.Program

	extractedHeap      rt.Lazy[*ExtractedHeap]
	extractedHeaps     rt.Lazy[rt.Map[string, *ExtractedHeap]]
	extractedModel     rt.Lazy[*ExtractedModel]
	modelAtLabel       rt.Lazy[rt.Map[string, *ExtractedModel]]
	domains            rt.Lazy[[]*DomainEntry]
	nonDomainFunctions rt.Lazy[[]*ExtractedFunction]
}

// NewConverter constructs a Converter.
func NewConverter(model *silver.Model, store Store, heap []Chunk, oldHeaps rt.Map[string, Heap], program *silver.Program) *Converter {
	return &Converter{model: model, store: store, heap: heap, oldHeaps: oldHeaps, program: program}
}

func (*Converter) Is_Converter()          {}
func (c *Converter) Model() *silver.Model { return c.model }
func (c *Converter) Store() Store         { return c.store }
func (c *Converter) Heap() []Chunk        { return c.heap }
func (c *Converter) OldHeaps() rt.Map[string, Heap] {
	return c.oldHeaps
}
func (c *Converter) Program() *silver.Program { return c.program }

func (c *Converter) ExtractedHeap() *ExtractedHeap {
	return c.extractedHeap.Get(func() *ExtractedHeap {
		return ConverterObj.ExtractHeap(c.heap, c.model)
	})
}

func (c *Converter) ExtractedHeaps() rt.Map[string, *ExtractedHeap] {
	return c.extractedHeaps.Get(func() rt.Map[string, *ExtractedHeap] {
		out := rt.EmptyMap[string, *ExtractedHeap]()
		for _, kv := range c.oldHeaps.Entries() {
			out = out.Updated(kv.F1, ConverterObj.ExtractHeap(kv.F2.Values(), c.model))
		}
		return out
	})
}

func (c *Converter) ExtractedModel() *ExtractedModel {
	return c.extractedModel.Get(func() *ExtractedModel {
		return ConverterObj.MapHeapToStore(c.store, c.ExtractedHeap(), c.model)
	})
}

func (c *Converter) ModelAtLabel() rt.Map[string, *ExtractedModel] {
	return c.modelAtLabel.Get(func() rt.Map[string, *ExtractedModel] {
		out := rt.EmptyMap[string, *ExtractedModel]()
		for _, kv := range c.ExtractedHeaps().Entries() {
			out = out.Updated(kv.F1, ConverterObj.MapHeapToStore(c.store, kv.F2, c.model))
		}
		return out
	})
}

func (c *Converter) Domains() []*DomainEntry {
	return c.domains.Get(func() []*DomainEntry {
		return ConverterObj.GetDomains(c.model, c.program)
	})
}

func (c *Converter) NonDomainFunctions() []*ExtractedFunction {
	return c.nonDomainFunctions.Get(func() []*ExtractedFunction {
		return ConverterObj.GetFunctions(c.model, c.program)
	})
}

func (c *Converter) ExtractVal(x *VarEntry) ExtractedModelEntry {
	return ConverterObj.MapLocalVar(
		rt.Some(x.Sort()),
		x,
		c.ExtractedHeap(),
		c.model,
		rt.EmptySet[string](),
		rt.Str(c.model.Entries().GetOrElse(ConverterObj.NullRefId(), func() silver.ModelEntry {
			return silver.NewConstantEntry("Ref!val!0")
		})),
	)
}
func (*Converter) ProductPrefix() string { return "Converter" }
func (c *Converter) ProductElements() []any {
	return []any{c.model, c.store, c.heap, c.oldHeaps, c.program}
}

// ExtractSequence is Converter.extractSequence.
func (o *ConverterObjT) ExtractSequence(model *silver.Model, heap *ExtractedHeap, nullRefName string,
	name string, elementSort Sort, encountered rt.Set[string]) ExtractedModelEntry {
	if !encountered.Contains(name) {
		newEncountered := encountered.Plus(name)
		// hopefully Seq_len can only contain integers
		lenTry, ok := func() (lenVal int, ok bool) {
			defer func() {
				if recover() != nil {
					ok = false
				}
			}()
			li := o.GetFunctionValue(model, "Seq_length", []silver.ValueEntry{silver.NewConstantEntry(name)}, Int).(*LitIntEntry)
			return converterBigIntToInt(li.value), true
		}()
		if ok {
			lenVal := lenTry
			values := make([]ExtractedModelEntry, 0)
			for i := 0; i < lenVal; i++ {
				valueEntry := o.GetFunctionValue(model, "Seq_index",
					[]silver.ValueEntry{silver.NewConstantEntry(name), silver.NewConstantEntry(strconv.Itoa(i))}, elementSort)
				// valueEntry might be a Ref or Sequence and has to be mapped as well
				finalEntry := o.MapLocalVar(rt.Some(elementSort), valueEntry, heap, model, newEncountered, nullRefName)
				values = rt.Append(values, finalEntry)
			}
			return NewSeqEntry(name, values)
		}
		return NewOtherEntry("unresolvable-length Sequence (unexpected)", "")
	}
	return NewRecursiveRefEntry(name)
}

// ExtractSet is Converter.extractSet.
func (o *ConverterObjT) ExtractSet(model *silver.Model, name string, elementSort Sort) ExtractedModelEntry {
	lenVal, ok := func() (lenVal int, ok bool) {
		defer func() {
			if recover() != nil {
				ok = false
			}
		}()
		li := o.GetFunctionValue(model, "Set_card", []silver.ValueEntry{silver.NewConstantEntry(name)}, Int).(*LitIntEntry)
		return converterBigIntToInt(li.value), true
	}()
	if !ok {
		lenVal = 0
	}
	set := rt.EmptySet[ExtractedModelEntry]()
	for _, x := range rt.Range(0, lenVal) {
		set = set.Plus(o.GetSomeEntry(elementSort, x))
	}
	return NewSetEntry(name, set)
}

// GetSomeEntry is Converter.getSomeEntry.
func (o *ConverterObjT) GetSomeEntry(sort_ Sort, num int) ExtractedModelEntry {
	switch x := sort_.(type) {
	case *BoolT:
		return NewLitBoolEntry(num%2 == 0)
	case *IntT:
		return NewLitIntEntry(big.NewInt(int64(num)))
	case *UserSort:
		return NewDomainValueEntry(rt.Str(x.Id()), strconv.Itoa(num))
	default:
		return NewVarEntry(fmt.Sprintf("%s!val!%d",
			strings.NewReplacer("[", "<", "]", ">").Replace(rt.Str(x.Id())), num), sort_)
	}
}

// MapLocalVar is Converter.mapLocalVar.
func (o *ConverterObjT) MapLocalVar(sort_ rt.Option[Sort], termEval ExtractedModelEntry, heap *ExtractedHeap,
	model *silver.Model, encountered rt.Set[string], nullRefName string) ExtractedModelEntry {
	name := rt.Str(termEval)
	if s, ok := sort_.Unpack(); ok {
		switch ss := s.(type) {
		case *IntT, *BoolT:
			return termEval
		case *RefT:
			m := rt.EmptyMap[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]]()
			// if Sort is Ref then termEval has to be of type VarEntry (?)

			// this list helps to recognize and handle cyclic references
			if name == nullRefName {
				return NewNullRefEntry(name)
			} else if !encountered.Contains(name) {
				newEncountered := encountered.Plus(name)
				for _, entry := range heap.entries {
					switch e := entry.(type) {
					case *FieldHeapEntry:
						if rt.Equal(termEval, e.recv) {
							recEntry := o.MapLocalVar(rt.Some(e.sort), e.entry, heap, model, newEncountered, nullRefName)
							m = m.Updated(e.field, rt.T2(recEntry, e.perm))
						}
					case *FVFEntry:
						ret := o.MapLocalVar(rt.Some(e.sort), fvfEntryValue(e, termEval), heap, model, newEncountered, nullRefName)
						perm := fvfEntryPerm(e, termEval)
						m = m.Updated(e.field, rt.T2(ret, perm))
					}
				}
				return NewRefEntry(name, m)
			} else {
				return NewRecursiveRefEntry(name)
			}
		case *Seq:
			return o.ExtractSequence(model, heap, nullRefName, name, ss.ElementsSort(), encountered)
		case *Set:
			return o.ExtractSet(model, name, ss.ElementsSort())
		case *UserSort:
			return termEval
		default:
			return termEval
		}
	}
	return termEval
}

// fvfEntryValue is values._1.getOrElse(termEval.asInstanceOf[VarEntry], values._2).
func fvfEntryValue(e *FVFEntry, termEval ExtractedModelEntry) ExtractedModelEntry {
	if v, ok := e.values.F1.Lookup(termEval.(*VarEntry)); ok {
		return v
	}
	return e.values.F2
}

// fvfEntryPerm is perms._1.getOrElse(termEval.asInstanceOf[VarEntry], perms._2).
func fvfEntryPerm(e *FVFEntry, termEval ExtractedModelEntry) rt.Option[*silver.Common_Rational] {
	if v, ok := e.perms.F1.Lookup(termEval.(*VarEntry)); ok {
		return v
	}
	return e.perms.F2
}

// TypeToSort is Converter.typeToSort.
func (o *ConverterObjT) TypeToSort(typ silver.Type) rt.Option[Sort] {
	var res rt.Option[Sort]
	func() {
		defer func() {
			if recover() != nil {
				res = rt.None[Sort]()
			}
		}()
		res = rt.Some[Sort](o.SymbolConverter().ToSort(typ))
	}()
	return res
}

// MapHeapToStore is Converter.mapHeapToStore.
func (o *ConverterObjT) MapHeapToStore(store Store, heap *ExtractedHeap, model *silver.Model) *ExtractedModel {
	m := rt.EmptyMap[string, ExtractedModelEntry]()
	nullRefName := rt.Str(model.Entries().GetOrElse("$Ref.null", func() silver.ModelEntry {
		return silver.NewConstantEntry("Ref!val!0")
	}))
	for _, kv := range store.TermValues().Entries() {
		variable := kv.F1
		term := kv.F2
		var localSort rt.Option[Sort] = rt.None[Sort]()
		var name string
		switch variable.(type) {
		case *silver.LocalVar:
			lv := variable.(*silver.LocalVar)
			localSort = o.TypeToSort(lv.Typ())
			name = lv.Name()
		case *silver.Result:
			r := variable.(*silver.Result)
			localSort = o.TypeToSort(r.Typ())
			name = "Result()"
		default:
			panic(rt.NewMatchError(variable))
		}
		termEval := o.EvaluateTerm(term, model, rt.EmptyMap[*Var, ExtractedModelEntry]())
		entry := o.MapLocalVar(localSort, termEval, heap, model, rt.EmptySet[string](), nullRefName)
		m = m.Updated(name, entry)
	}
	return NewExtractedModel(m)
}

// converterToMap is silicon.toMap for pairs.
func converterToMap[K, V any](es []rt.Tuple2[K, V]) rt.Map[K, V] {
	out := rt.EmptyMap[K, V]()
	for _, e := range es {
		out = out.Updated(e.F1, e.F2)
	}
	return out
}

// GetDomains extracts domains from a program. Only the ones that are used in the program; no generics.
// It also extracts all instances (translates the generics to concrete values).
func (o *ConverterObjT) GetDomains(model *silver.Model, program *silver.Program) []*DomainEntry {
	domains := silver.Node_DeepCollect(program, func(n silver.Node) (*silver.Domain, bool) {
		d, ok := n.(*silver.Domain)
		return d, ok
	})
	type domPair struct {
		first  *silver.Domain
		second rt.Map[*silver.TypeVar, silver.Type]
	}
	concreteDomsRaw := make([]rt.Tuple2[string, rt.Map[*silver.TypeVar, silver.Type]], 0)
	for _, n := range silver.Node_DeepCollect(program, func(n silver.Node) (any, bool) {
		switch x := n.(type) {
		case *silver.DomainType:
			return rt.T2(x.DomainName(), x.PartialTypVarsMap()), true
		case *silver.DomainFuncApp:
			return rt.T2(x.DomainName(), x.TypVarMap()), true // sometimes we use a function without having an actual member of this...
		default:
			return nil, false
		}
	}) {
		pair := n.(rt.Tuple2[string, rt.Map[*silver.TypeVar, silver.Type]])
		concreteDomsRaw = append(concreteDomsRaw, pair)
	}
	// make sure we have all possible mappings without duplicates
	filtered := make([]rt.Tuple2[string, rt.Map[*silver.TypeVar, silver.Type]], 0)
	for _, tf := range concreteDomsRaw {
		if o.ContainsTypeVar(tf.F2.Values()) {
			continue
		}
		filtered = append(filtered, tf)
	}
	concreteDoms := rt.SetOf(filtered...)
	// changing the typevars to the actual ones
	doms := make([]domPair, 0)
	for _, x := range domains {
		if len(x.TypVars()) == 0 {
			doms = append(doms, domPair{x, rt.EmptyMap[*silver.TypeVar, silver.Type]()})
		} else {
			for _, y := range concreteDoms.ToSeq() {
				if y.F1 == x.Name() {
					doms = append(doms, domPair{x, y.F2})
				}
			}
		}
	}
	out := make([]*DomainEntry, 0, len(doms))
	for _, x := range doms {
		var types []silver.Type
		func() {
			defer func() {
				if recover() != nil {
					types = []silver.Type{}
				}
			}()
			types = make([]silver.Type, 0, len(x.first.TypVars()))
			for _, tv := range x.first.TypVars() {
				types = append(types, x.second.Apply(tv))
			}
		}()
		translatedFunctions := make([]*ExtractedFunction, 0, len(x.first.Functions()))
		for _, y := range x.first.Functions() {
			translatedFunctions = append(translatedFunctions, o.TranslateFunction(model, y, x.second, program))
		}
		out = append(out, NewDomainEntry(x.first.Name(), types, translatedFunctions))
	}
	return out
}

// ContainsTypeVar is Converter.containsTypeVar.
func (o *ConverterObjT) ContainsTypeVar(s []silver.Type) bool {
	return rt.Exists(s, func(x silver.Type) bool {
		_, ok := x.(*silver.TypeVar)
		return ok
	})
}

// GetFunctions extracts all non domain internal functions.
func (o *ConverterObjT) GetFunctions(model *silver.Model, program *silver.Program) []*ExtractedFunction {
	funcs := silver.Node_DeepCollect(program, func(n silver.Node) (*silver.Function, bool) {
		f, ok := n.(*silver.Function)
		return f, ok
	})
	out := make([]*ExtractedFunction, 0, len(funcs))
	for _, x := range funcs {
		out = append(out, o.TranslateFunction(model, x, rt.EmptyMap[*silver.TypeVar, silver.Type](), program))
	}
	return out
}

// Errorfunc is Converter.errorfunc.
func (o *ConverterObjT) Errorfunc(problem string) *ExtractedFunction {
	return NewExtractedFunction("ERROR", []Sort{}, Unit,
		rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry](), NewOtherEntry("ERROR", problem))
}

// TranslateFunction extracts the function instances by searching for the most likely match translating the
// values in the internal rep. func_ is the function to translate; genmap is the map of generic types to concrete types.
func (o *ConverterObjT) TranslateFunction(model *silver.Model, func_ silver.FuncLike,
	genmap rt.Map[*silver.TypeVar, silver.Type], program *silver.Program) *ExtractedFunction {
	toSort := func(typ silver.Type) rt.Either[error, Sort] {
		var res rt.Either[error, Sort]
		func() {
			defer func() {
				if r := recover(); r != nil {
					res = rt.Left[error, Sort](rt.AsError(r))
				}
			}()
			res = rt.Right[error, Sort](o.SymbolConverter().ToSort(typ))
		}()
		return res
	}
	toSortWithSubstitutions := func(typ silver.Type, typeErrorMsg string) rt.Either[string, Sort] {
		first := toSort(typ)
		if first.IsRight() {
			return rt.Right[string, Sort](first.RightGet())
		}
		switch x := typ.(type) {
		case silver.GenericType:
			r := toSort(x.Substitute(genmap))
			if r.IsRight() {
				return rt.Right[string, Sort](r.RightGet())
			}
			return rt.Left[string, Sort](typeErrorMsg)
		case *silver.TypeVar:
			r := toSort(genmap.Apply(x))
			if r.IsRight() {
				return rt.Right[string, Sort](r.RightGet())
			}
			return rt.Left[string, Sort](typeErrorMsg)
		default:
			return rt.Left[string, Sort]("type not resolvable")
		}
	}

	fname := func_.Name()
	resTyp := func_.Typ()

	argSortErrors := make([]string, 0)
	argSort := make([]Sort, 0)
	for _, x := range func_.FormalArgs() {
		argTyp := x.Typ()
		r := toSortWithSubstitutions(argTyp, fmt.Sprintf("typeError in arg type %s", rt.Str(argTyp)))
		if r.IsRight() {
			argSort = append(argSort, r.RightGet())
		} else {
			argSortErrors = append(argSortErrors, r.LeftGet())
		}
	}
	if len(argSortErrors) > 0 {
		return o.Errorfunc(fmt.Sprintf("%s %s", fname, argSortErrors[0]))
	}

	resSortE := toSortWithSubstitutions(resTyp, fmt.Sprintf("typeError in return type %s", rt.Str(resTyp)))
	if resSortE.IsLeft() {
		return o.Errorfunc(fmt.Sprintf("%s %s", fname, resSortE.LeftGet()))
	}
	resSort := resSortE.RightGet()

	var smtfunc Identifier
	switch t := func_.(type) {
	case *silver.Function:
		smtfunc = o.SymbolConverter().ToFunction3(t, program).Id()
	case *silver.DomainFunc:
		// BackendFunc is a DomainFunc with an interpretation
		if t.Interpretation().IsDefined() {
			smtfunc = o.SymbolConverter().ToFunction(t, program).Id()
		} else {
			smtfunc = o.SymbolConverter().ToFunction2(t, rt.Append(argSort, resSort), program).Id()
		}
	default:
		panic(rt.NewMatchError(func_))
	}
	kek := strings.NewReplacer("[", "<", "]", ">", ", ", "~_").Replace(rt.Str(smtfunc))
	entries := model.Entries()
	keys := entries.Keys()
	modelFuncname := ""
	found := false
	for _, k := range keys {
		if strings.Contains(k, fname+"%limited") {
			modelFuncname = k
			found = true
			break
		}
	}
	if !found {
		for _, k := range keys {
			if k == fname {
				modelFuncname = k
				found = true
				break
			}
		}
	}
	if !found {
		for _, k := range keys {
			if k == kek {
				modelFuncname = k
				found = true
				break
			}
		}
	}
	if !found {
		return o.Errorfunc(fmt.Sprintf("%s model function not found", fname))
	}
	if me, ok := entries.Get(modelFuncname).Unpack(); ok {
		switch m := me.(type) {
		// A function could be either heap-dependent or heap-independent. If it is the former, each entry's first argument
		// is of type snap. To align this with the function's definition, we add a new parameter to the function of type snap.
		// We identify a heap-dependent function by checking if it contains the keyword "%limited".
		case *silver.MapEntry:
			if strings.Contains(modelFuncname, "%limited") {
				argSort = rt.Append([]Sort{Snap}, argSort...)
			}
			options := rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry]()
			func() {
				defer func() {
					if recover() != nil {
						options = rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry]()
					}
				}()
				pairs := make([]rt.Tuple2[[]ExtractedModelEntry, ExtractedModelEntry], 0)
				for _, x := range m.Options().Entries() {
					keyEntries := make([]ExtractedModelEntry, 0)
					for i, y := range x.F1 {
						if i < len(argSort) {
							keyEntries = append(keyEntries, o.GetConstantEntry(argSort[i], y))
						}
					}
					pairs = append(pairs, rt.T2(keyEntries, o.GetConstantEntry(resSort, x.F2)))
				}
				options = converterToMap(pairs)
			}()
			return NewExtractedFunction(fname, argSort, resSort, options, o.GetConstantEntry(resSort, m.Default()))
		case *silver.ConstantEntry:
			return NewExtractedFunction(fname, argSort, resSort, rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry](),
				o.GetConstantEntry(resSort, silver.NewConstantEntry(m.Value())))
		case *silver.ApplicationEntry:
			return NewExtractedFunction(fname, argSort, resSort, rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry](),
				o.GetConstantEntry(resSort, silver.NewApplicationEntry(m.Name(), m.Arguments())))
		default:
			return NewExtractedFunction(fname, argSort, resSort, rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry](),
				o.GetConstantEntry(resSort, me))
		}
	}
	return NewExtractedFunction(fname, argSort, resSort, rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry](),
		NewOtherEntry(fname, "function not found"))
}

// converterBigIntToInt is BigInt.toInt: the low-order 32 bits.
func converterBigIntToInt(x *big.Int) int {
	low := new(big.Int).And(x, big.NewInt(0xffffffff)) // two's complement, like java.math.BigInteger.intValue
	return int(int32(uint32(low.Uint64())))
}
