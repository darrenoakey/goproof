// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/reporting/SiliconResolvedCounterexample.scala

package silicon

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

/**
 * Transforms the model returned by the SMT solver into a Viper counterexample. One can choose
 * between a "raw" CE and a "resolved" CE (see viper.silver.verifier.Counterexample).
 */

/**
 * CounterexampleGenerator class used for generating a "resolved" CE.
 */
type SiliconResolvedCounterexample struct {
	SiliconCounterexampleBase
	silver.ResolvedCounterexampleBase

	model              *silver.Model
	internalStore      Store
	heap               []Chunk
	oldHeaps           rt.Map[string, Heap]
	program            *silver.Program
	rawCE              *SiliconRawCounterexample
	ceStore            *silver.StoreCounterexample
	refOcc             rt.Map[string, rt.Tuple2[string, int]]
	nameTranslationMap rt.Map[string, string]
	ceHeaps            []rt.Tuple2[string, *silver.HeapCounterexample]
	domainEntries      []*silver.BasicDomainEntry
	functionEntries    []*silver.BasicFunctionEntry
}

// NewSiliconResolvedCounterexample constructs a SiliconResolvedCounterexample.
func NewSiliconResolvedCounterexample(model *silver.Model, internalStore Store, heap []Chunk,
	oldHeaps rt.Map[string, Heap], program *silver.Program) *SiliconResolvedCounterexample {
	x := &SiliconResolvedCounterexample{
		model: model, internalStore: internalStore, heap: heap, oldHeaps: oldHeaps, program: program,
	}
	x.SiliconCounterexampleBase.InitSelf(x)
	x.ResolvedCounterexampleBase.InitSelf(x)
	x.rawCE = NewSiliconRawCounterexample(model, internalStore, heap, oldHeaps, program)
	x.ceStore, x.refOcc = SiliconResolvedCounterexampleObj.DetStore(internalStore, x.rawCE.basicVariables, x.rawCE.AllCollections())
	x.nameTranslationMap = SiliconResolvedCounterexampleObj.DetTranslationMap(x.rawCE.basicVariables, x.rawCE.AllCollections(), x.refOcc)
	rev := reverseTuple2s(x.rawCE.allRawHeaps)
	for _, bh := range rev {
		x.ceHeaps = append(x.ceHeaps, rt.T2(bh.F1, SiliconResolvedCounterexampleObj.DetHeap(bh.F2, program, x.rawCE.AllCollections(), x.nameTranslationMap, model)))
	}
	x.domainEntries = SiliconResolvedCounterexampleObj.DetTranslatedDomains(x.rawCE.domainEntries, x.nameTranslationMap)
	x.functionEntries = SiliconResolvedCounterexampleObj.DetTranslatedFunctions(x.rawCE.nonDomainFunctions, x.nameTranslationMap)
	return x
}

func (*SiliconResolvedCounterexample) Is_SiliconCounterexample()  {}
func (*SiliconResolvedCounterexample) Is_ResolvedCounterexample() {}

func (x *SiliconResolvedCounterexample) Model() *silver.Model                 { return x.model }
func (x *SiliconResolvedCounterexample) InternalStore() Store                 { return x.internalStore }
func (x *SiliconResolvedCounterexample) Heap() []Chunk                        { return x.heap }
func (x *SiliconResolvedCounterexample) OldHeaps() rt.Map[string, Heap]              { return x.oldHeaps }
func (x *SiliconResolvedCounterexample) Program() *silver.Program             { return x.program }
func (x *SiliconResolvedCounterexample) RawCE() silver.RawCounterexample      { return x.rawCE }
func (x *SiliconResolvedCounterexample) CeStore() *silver.StoreCounterexample { return x.ceStore }
func (x *SiliconResolvedCounterexample) RefOcc() rt.Map[string, rt.Tuple2[string, int]] {
	return x.refOcc
}
func (x *SiliconResolvedCounterexample) NameTranslationMap() rt.Map[string, string] {
	return x.nameTranslationMap
}
func (x *SiliconResolvedCounterexample) CeHeaps() []rt.Tuple2[string, *silver.HeapCounterexample] {
	return x.ceHeaps
}
func (x *SiliconResolvedCounterexample) DomainEntries() []*silver.BasicDomainEntry {
	return x.domainEntries
}
func (x *SiliconResolvedCounterexample) FunctionEntries() []*silver.BasicFunctionEntry {
	return x.functionEntries
}

func (x *SiliconResolvedCounterexample) String() string {
	finalString := "      Resolved Counterexample: \n"
	finalString += "   Store: \n"
	if len(x.ceStore.StoreEntries()) > 0 {
		parts := make([]string, 0, len(x.ceStore.StoreEntries()))
		for _, e := range x.ceStore.StoreEntries() {
			parts = append(parts, e.String())
		}
		finalString += strings.Join(parts, "\n") + "\n"
	}
	hasHeap := false
	for _, y := range x.ceHeaps {
		if len(y.F2.HeapEntries()) > 0 {
			hasHeap = true
			break
		}
	}
	if hasHeap {
		for _, y := range x.ceHeaps {
			if len(y.F2.HeapEntries()) > 0 {
				finalString += "   " + y.F1 + " Heap: \n" + y.F2.String()
			}
		}
	}
	if len(x.DomainsAndFunctions()) > 0 {
		finalString += "   Domains: \n"
		finalString += rt.MkString(x.DomainsAndFunctions(), "", "\n", "\n")
	}
	return finalString
}

func (x *SiliconResolvedCounterexample) WithStore(s Store) SiliconCounterexample {
	return NewSiliconResolvedCounterexample(x.model, s, x.heap, x.oldHeaps, x.program)
}
func (*SiliconResolvedCounterexample) ProductPrefix() string { return "SiliconResolvedCounterexample" }
func (x *SiliconResolvedCounterexample) ProductElements() []any {
	return []any{x.model, x.internalStore, x.heap, x.oldHeaps, x.program}
}

// reverseTuple2s is `seq.reverse` for pairs.
func reverseTuple2s(xs []rt.Tuple2[string, *silver.RawHeap]) []rt.Tuple2[string, *silver.RawHeap] {
	out := make([]rt.Tuple2[string, *silver.RawHeap], len(xs))
	for i := range xs {
		out[i] = xs[len(xs)-1-i]
	}
	return out
}

/**
 * CounterexampleGenerator class used for generating a "raw" CE.
 */
type SiliconRawCounterexample struct {
	SiliconCounterexampleBase
	silver.RawCounterexampleBase

	model              *silver.Model
	internalStore      Store
	heap               []Chunk
	oldHeaps           rt.Map[string, Heap]
	program            *silver.Program
	basicVariables     []*silver.CEVariable
	allSequences       []*silver.CECollection
	allSets            []*silver.CECollection
	allMultisets       []*silver.CECollection
	allMaps            []*silver.CECollection
	allRawHeaps        []rt.Tuple2[string, *silver.RawHeap]
	domainEntries      []*silver.BasicDomainEntry
	nonDomainFunctions []*silver.BasicFunctionEntry
}

// NewSiliconRawCounterexample constructs a SiliconRawCounterexample.
func NewSiliconRawCounterexample(model *silver.Model, internalStore Store, heap []Chunk,
	oldHeaps rt.Map[string, Heap], program *silver.Program) *SiliconRawCounterexample {
	x := &SiliconRawCounterexample{
		model: model, internalStore: internalStore, heap: heap, oldHeaps: oldHeaps, program: program,
	}
	x.SiliconCounterexampleBase.InitSelf(x)
	x.RawCounterexampleBase.InitSelf(x)
	x.basicVariables = SiliconRawCounterexampleObj.DetBasicVariables(model, internalStore)
	x.allSequences = SiliconRawCounterexampleObj.DetSequences(model)
	x.allSets = SiliconRawCounterexampleObj.DetSets(model)
	x.allMultisets = SiliconRawCounterexampleObj.DetMultisets(model)
	x.allMaps = SiliconRawCounterexampleObj.DetMaps(model)
	x.allRawHeaps = []rt.Tuple2[string, *silver.RawHeap]{
		rt.T2("current", silver.NewRawHeap(SiliconRawCounterexampleObj.DetHeap(model, heap, program.PredicatesByName()))),
	}
	for _, oh := range oldHeaps.Entries() {
		n, h := oh.F1, oh.F2
		x.allRawHeaps = rt.Prepend(rt.T2[string, *silver.RawHeap](n,
			silver.NewRawHeap(SiliconRawCounterexampleObj.DetHeap(model, h.Values(), program.PredicatesByName()))), x.allRawHeaps)
	}
	x.domainEntries = SiliconRawCounterexampleObj.GetAllDomains(model, program)
	x.nonDomainFunctions = SiliconRawCounterexampleObj.GetAllFunctions(model, program)
	return x
}

func (*SiliconRawCounterexample) Is_SiliconCounterexample() {}
func (*SiliconRawCounterexample) Is_RawCounterexample()     {}

func (x *SiliconRawCounterexample) Model() *silver.Model                 { return x.model }
func (x *SiliconRawCounterexample) InternalStore() Store                 { return x.internalStore }
func (x *SiliconRawCounterexample) Heap() []Chunk                        { return x.heap }
func (x *SiliconRawCounterexample) OldHeaps() rt.Map[string, Heap]              { return x.oldHeaps }
func (x *SiliconRawCounterexample) Program() *silver.Program             { return x.program }
func (x *SiliconRawCounterexample) BasicVariables() []*silver.CEVariable { return x.basicVariables }
func (x *SiliconRawCounterexample) AllSequences() []*silver.CECollection { return x.allSequences }
func (x *SiliconRawCounterexample) AllSets() []*silver.CECollection      { return x.allSets }
func (x *SiliconRawCounterexample) AllMultisets() []*silver.CECollection { return x.allMultisets }
func (x *SiliconRawCounterexample) AllMaps() []*silver.CECollection      { return x.allMaps }
func (x *SiliconRawCounterexample) AllRawHeaps() []rt.Tuple2[string, *silver.RawHeap] {
	return x.allRawHeaps
}
func (x *SiliconRawCounterexample) SetAllRawHeaps(v []rt.Tuple2[string, *silver.RawHeap]) {
	x.allRawHeaps = v
}
func (x *SiliconRawCounterexample) RawHeaps() []rt.Tuple2[string, *silver.RawHeap] {
	return x.allRawHeaps
}
func (x *SiliconRawCounterexample) DomainEntries() []*silver.BasicDomainEntry { return x.domainEntries }
func (x *SiliconRawCounterexample) NonDomainFunctions() []*silver.BasicFunctionEntry {
	return x.nonDomainFunctions
}

func (x *SiliconRawCounterexample) String() string {
	finalString := "      Raw Counterexample: \n"
	finalString += "   Local Information:\n"
	if len(x.basicVariables) > 0 {
		parts := make([]string, 0, len(x.basicVariables))
		for _, v := range x.basicVariables {
			parts = append(parts, v.String())
		}
		finalString += strings.Join(parts, "\n") + "\n"
	}
	cols := x.AllCollections()
	if len(cols) > 0 {
		parts := make([]string, 0, len(cols))
		for _, v := range cols {
			parts = append(parts, v.String())
		}
		finalString += strings.Join(parts, "\n") + "\n"
	}
	hasHeap := false
	for _, y := range x.allRawHeaps {
		if y.F2.RawHeapEntries().NonEmpty() {
			hasHeap = true
			break
		}
	}
	if hasHeap {
		parts := make([]string, 0, len(x.allRawHeaps))
		for _, y := range x.allRawHeaps {
			if y.F2.RawHeapEntries().NonEmpty() {
				parts = append(parts, "   "+y.F1+" Heap: \n"+y.F2.String())
			}
		}
		finalString += strings.Join(parts, "\n") + "\n"
	}
	if len(x.domainEntries) > 0 || len(x.nonDomainFunctions) > 0 {
		finalString += "   Domains:\n"
	}
	if len(x.domainEntries) > 0 {
		parts := make([]string, 0, len(x.domainEntries))
		for _, d := range x.domainEntries {
			parts = append(parts, d.String())
		}
		finalString += strings.Join(parts, "\n") + "\n"
	}
	if len(x.nonDomainFunctions) > 0 {
		parts := make([]string, 0, len(x.nonDomainFunctions))
		for _, f := range x.nonDomainFunctions {
			parts = append(parts, f.String())
		}
		finalString += strings.Join(parts, "\n") + "\n"
	}
	return finalString
}

func (x *SiliconRawCounterexample) WithStore(s Store) SiliconCounterexample {
	return NewSiliconRawCounterexample(x.model, s, x.heap, x.oldHeaps, x.program)
}
func (*SiliconRawCounterexample) ProductPrefix() string { return "SiliconRawCounterexample" }
func (x *SiliconRawCounterexample) ProductElements() []any {
	return []any{x.model, x.internalStore, x.heap, x.oldHeaps, x.program}
}

// SiliconRawCounterexampleObjT is the companion object SiliconRawCounterexample.
type SiliconRawCounterexampleObjT struct {
	termconverter   rt.Lazy[TermConverter[string, string, string]]
	symbolConverter rt.Lazy[SymbolConverter]
	snapUnitId      rt.Lazy[string]
	nullRefId       rt.Lazy[string]
}

var SiliconRawCounterexampleObj = &SiliconRawCounterexampleObjT{}

// DetBasicVariables determines the local variables and their value.
func (o *SiliconRawCounterexampleObjT) DetBasicVariables(model *silver.Model, store Store) []*silver.CEVariable {
	res := make([]*silver.CEVariable, 0)
	for _, kv := range store.Values().Entries() {
		k := kv.F1
		v := kv.F2.F1
		vStr := rt.Str(v)
		kName := k.Name()
		if strings.Contains(vStr, "@") {
			if x, ok := model.Entries().Get(vStr).Unpack(); ok {
				var varTyp rt.Option[silver.Type] = rt.None[silver.Type]()
				if lv, ok := k.(*silver.LocalVar); ok {
					varTyp = rt.Some[silver.Type](lv.Typ())
				}
				if _, ok := x.(*silver.ConstantEntry); ok {
					res = rt.Prepend(silver.NewCEVariable(kName, silver.CounterexampleValue.Literal(rt.Str(x), varTyp), varTyp), res)
				} else if _, ok := x.(*silver.ApplicationEntry); ok {
					res = rt.Prepend(silver.NewCEVariable(kName, silver.CounterexampleValue.Literal(rt.Str(x), varTyp), varTyp), res)
				} else {
					fmt.Printf("Couldn't find a ConstantEntry or ApplicationEntry for the Variable: %s\n", kName)
				}
			}
		} else {
			var varTyp rt.Option[silver.Type] = rt.None[silver.Type]()
			if lv, ok := k.(*silver.LocalVar); ok {
				varTyp = rt.Some[silver.Type](lv.Typ())
			}
			res = rt.Prepend(silver.NewCEVariable(kName, silver.CounterexampleValue.Literal(vStr, varTyp), varTyp), res)
		}
	}
	if model.Entries().Contains("$Ref.null") {
		nullRef := model.Entries().Get("$Ref.null").Get()
		if _, ok := nullRef.(*silver.ConstantEntry); ok {
			res = rt.Prepend(silver.NewCEVariable("null",
				silver.CounterexampleValue.Literal(rt.Str(nullRef), rt.Some[silver.Type](silver.Ref)), rt.Some[silver.Type](silver.Ref)), res)
		}
	}
	return res
}

// srceModelEntries iterates model.entries in order: (name, value).
func srceModelEntries(model *silver.Model) []rt.Tuple2[string, silver.ModelEntry] {
	return model.Entries().Entries()
}

// srceMapEntryOptions returns the options of a MapEntry as (key seq, value), or ok=false when not a MapEntry.
func srceMapEntryOptions(opValues silver.ModelEntry) ([]rt.Tuple2[[]silver.ValueEntry, silver.ValueEntry], bool) {
	if me, ok := opValues.(*silver.MapEntry); ok {
		return me.Options().Entries(), true
	}
	return nil, false
}

// srceToStringEntries maps a key sequence to strings.
func srceToStringEntries(k []silver.ValueEntry) []string {
	out := make([]string, 0, len(k))
	for _, x := range k {
		out = append(out, rt.Str(x))
	}
	return out
}

// srceToInt is Scala String.toInt (java.lang.Integer.parseInt).
func srceToInt(s string) int {
	n, err := strconv.ParseInt(s, 10, 32)
	if err != nil {
		panic(&rt.IllegalArgumentException{Throwable: rt.NewThrowable("java.lang.NumberFormatException", "For input string: \""+s+"\"")})
	}
	return int(n)
}

// srceToBoolean is Scala String.toBoolean.
func srceToBoolean(s string) bool {
	if strings.EqualFold(s, "true") {
		return true
	}
	if strings.EqualFold(s, "false") {
		return false
	}
	panic(rt.NewIllegalArgumentException("For input string: \"" + s + "\""))
}

// DetSequences defines every sequence that can be extracted in the model. The entries of the sequences still consist of identifiers
// and are not assigned to their actual value. Additionally, not every sequence in the output set will be mentioned
// in the "resolved" CE as only sequences that are used in the method containing the verification error will be mentioned there.
func (o *SiliconRawCounterexampleObjT) DetSequences(model *silver.Model) []*silver.CECollection {
	seed, ops := o.seedSequences(model)
	res := o.applySequenceOperations(seed, ops)
	out := make([]*silver.CECollection, 0, res.Len())
	for _, kv := range res.Entries() {
		out = append(out, o.sequenceToCollection(kv.F1, kv.F2))
	}
	return out
}

// seedSequences is phase 1 of DetSequences: seed `res` with the directly-known sequences
// (empty, singletons, ranges, and the skeleton of length-known sequences) and collect the
// compositional operations (append/take/drop/index/update) into the returned operation map for applySequenceOperations.
func (o *SiliconRawCounterexampleObjT) seedSequences(model *silver.Model) (rt.Map[string, []string], rt.Map[rt.Tuple2[string, []string], string]) {
	res := rt.EmptyMap[string, []string]()
	tempMap := rt.EmptyMap[rt.Tuple2[string, []string], string]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Seq_length" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					k, v := kv2.F1, kv2.F2
					res = res.Updated(rt.Str(k[0]), rt.Fill(srceToInt(rt.Str(v)), func() string { return "#undefined" }))
				}
			}
		} else if opName == "Seq_empty" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					res = res.Updated(rt.Str(kv2.F2), []string{})
				}
			}
		} else if opName == "Seq_singleton" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					k, v := kv2.F1, kv2.F2
					res = res.Updated(rt.Str(v), []string{rt.Str(k[0])})
				}
			}
		} else if opName == "Seq_range" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					k, v := kv2.F1, kv2.F2
					_, k0 := k[0].(*silver.ConstantEntry)
					_, k1 := k[1].(*silver.ConstantEntry)
					if k0 && k1 {
						rs := rt.Range(srceToInt(rt.Str(k[0])), srceToInt(rt.Str(k[1])))
						elems := make([]string, 0, len(rs))
						for _, x := range rs {
							elems = append(elems, strconv.Itoa(x))
						}
						res = res.Updated(rt.Str(v), elems)
					}
				}
			}
		} else if strings.HasPrefix(opName, "Seq_") {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					tempMap = tempMap.Updated(rt.T2(opName, srceToStringEntries(kv2.F1)), rt.Str(kv2.F2))
				}
			}
		}
	}
	return res, tempMap
}

// applySequenceOperations is phase 2 of DetSequences: apply the compositional sequence
// operations until a fixpoint (an operation can only be applied once its operand sequences are known).
func (o *SiliconRawCounterexampleObjT) applySequenceOperations(seed rt.Map[string, []string], seedOps rt.Map[rt.Tuple2[string, []string], string]) rt.Map[string, []string] {
	res := seed
	tempMap := seedOps
	found := true
	for found {
		found = false
		entries := tempMap.Entries()
		for _, kv := range entries {
			opName, k, v := kv.F1.F1, kv.F1.F2, kv.F2
			if opName == "Seq_append" {
				x, ok1 := res.Lookup(k[0])
				y, ok2 := res.Lookup(k[1])
				if ok1 && ok2 {
					if !res.Contains(v) {
						res = res.Updated(v, rt.Append(x, y...))
						tempMap = tempMap.Removed(kv.F1)
						found = true
					}
				}
			} else if opName == "Seq_take" {
				if x, ok := res.Lookup(k[0]); ok {
					if !strings.HasPrefix(k[1], "(") {
						res = res.Updated(v, rt.Take(x, srceToInt(k[1])))
					}
					tempMap = tempMap.Removed(kv.F1)
					found = true
				}
			} else if opName == "Seq_drop" {
				if x, ok := res.Lookup(k[0]); ok {
					if !strings.HasPrefix(k[1], "(") {
						res = res.Updated(v, rt.Drop(x, srceToInt(k[1])))
					}
					tempMap = tempMap.Removed(kv.F1)
					found = true
				}
			} else if opName == "Seq_index" {
				if x, ok := res.Lookup(k[0]); ok {
					if !strings.HasPrefix(k[1], "(") && srceToInt(k[1]) < len(x) {
						res = res.Updated(k[0], rt.Updated(x, srceToInt(k[1]), v))
					}
					tempMap = tempMap.Removed(kv.F1)
					found = true
				}
			} else if opName == "Seq_update" {
				if x, ok := res.Lookup(k[0]); ok {
					if !strings.HasPrefix(k[1], "(") {
						res = res.Updated(v, rt.Updated(x, srceToInt(k[1]), k[2]))
					}
					tempMap = tempMap.Removed(kv.F1)
					found = true
				}
			}
		}
	}
	return res
}

// sequenceToCollection is phase 3 of DetSequences: turn a reconstructed sequence into its CECollection AST value.
func (o *SiliconRawCounterexampleObjT) sequenceToCollection(id string, elements []string) *silver.CECollection {
	elemTyp := o.DetASTTypeFromString(srceReplaceAll(id, ".*?<(.*)>.*", "$1"))
	elems := make([]silver.Exp, 0, len(elements))
	for _, e := range elements {
		elems = append(elems, silver.CounterexampleValue.Literal(e, elemTyp))
	}
	var value silver.Exp
	if len(elems) == 0 {
		value = silver.NewEmptySeq(srceGetOrElseType(elemTyp, silver.InternalTypeObj), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	} else {
		value = silver.NewExplicitSeq(elems, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	}
	return silver.NewCECollection(id, value)
}

// srceGetOrElseType is Option.getOrElse for a Type option.
func srceGetOrElseType(o rt.Option[silver.Type], def silver.Type) silver.Type {
	if v, ok := o.Unpack(); ok {
		return v
	}
	return def
}

// srceReplaceAll is Scala String.replaceAll(regex, replacement).
func srceReplaceAll(s string, pattern string, replacement string) string {
	re, err := regexp.Compile(pattern)
	if err != nil {
		panic(rt.NewRuntimeException(err.Error()))
	}
	return re.ReplaceAllString(s, replacement)
}

// DetSets defines every set that can be extracted in the model. The entries of the sets still consist of identifiers
// and are not assigned to their actual value. Additionally, not every set in the output set will be mentioned
// in the "resolved" CE as only sets that are used in the method containing the verification error will be mentioned there.
func (o *SiliconRawCounterexampleObjT) DetSets(model *silver.Model) []*silver.CECollection {
	seed := o.seedSets(model)
	res := o.applySetOperations(model, seed)
	out := make([]*silver.CECollection, 0, res.Len())
	for _, kv := range res.Entries() {
		out = append(out, o.setToCollection(kv.F1, kv.F2))
	}
	return out
}

// seedSets is phase 1 of DetSets: seed with the directly-known sets (empty sets, singletons, and cardinality-zero sets).
func (o *SiliconRawCounterexampleObjT) seedSets(model *silver.Model) rt.Map[string, rt.Set[string]] {
	res := rt.EmptyMap[string, rt.Set[string]]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Set_empty" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					res = res.Updated(rt.Str(kv2.F2), rt.EmptySet[string]())
				}
			} else if ce, ok := opValues.(*silver.ConstantEntry); ok && ce.Value() != "false" && ce.Value() != "true" {
				res = res.Updated(ce.Value(), rt.EmptySet[string]())
			}
		}
		if opName == "Set_singleton" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					res = res.Updated(rt.Str(kv2.F2), rt.SetOf(rt.Str(kv2.F1[0])))
				}
			}
		}
		if opName == "Set_card" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					if strings.HasPrefix(rt.Str(kv2.F2), "0") {
						res = res.Updated(rt.Str(kv2.F1[0]), rt.EmptySet[string]())
					}
				}
			}
		}
	}
	return res
}

// applySetOperations is phase 2 of DetSets: extend seed by applying, to a fixpoint, first the
// element operations (unionone and membership in), then the binary operations (union/intersection/difference).
func (o *SiliconRawCounterexampleObjT) applySetOperations(model *silver.Model, seed rt.Map[string, rt.Set[string]]) rt.Map[string, rt.Set[string]] {
	res := seed
	tempMap := rt.EmptyMap[rt.Tuple2[string, []string], string]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Set_unionone" || opName == "Set_in" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					tempMap = tempMap.Updated(rt.T2(opName, srceToStringEntries(kv2.F1)), rt.Str(kv2.F2))
				}
			}
		}
	}
	for tempMap.NonEmpty() {
		entries := tempMap.Entries()
		for _, kv := range entries {
			opName, k, v := kv.F1.F1, kv.F1.F2, kv.F2
			if opName == "Set_unionone" {
				if x, ok := res.Lookup(k[0]); ok {
					res = res.Updated(v, x.Union(rt.SetOf(k[1])))
					tempMap = tempMap.Removed(kv.F1)
				}
			} else if opName == "Set_in" {
				if x, ok := res.Lookup(k[1]); ok {
					if srceToBoolean(v) {
						res = res.Updated(k[1], x.Union(rt.SetOf(k[0])))
					}
				} else if srceToBoolean(v) {
					res = res.Updated(k[1], rt.SetOf(k[0]))
				}
				tempMap = tempMap.Removed(kv.F1)
			}
		}
	}
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Set_union" || opName == "Set_difference" || opName == "Set_intersection" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					tempMap = tempMap.Updated(rt.T2(opName, srceToStringEntries(kv2.F1)), rt.Str(kv2.F2))
				}
			}
		}
	}
	for tempMap.NonEmpty() {
		entries := tempMap.Entries()
		for _, kv := range entries {
			opName, k, v := kv.F1.F1, kv.F1.F2, kv.F2
			firstSet, ok1 := res.Lookup(k[0])
			secondSet, ok2 := res.Lookup(k[1])
			if ok1 && ok2 {
				if opName == "Set_union" {
					res = res.Updated(v, firstSet.Union(secondSet))
					tempMap = tempMap.Removed(kv.F1)
				} else if opName == "Set_intersection" {
					res = res.Updated(v, firstSet.Intersect(secondSet))
					tempMap = tempMap.Removed(kv.F1)
				} else if opName == "Set_difference" {
					res = res.Updated(v, firstSet.Diff(secondSet))
					tempMap = tempMap.Removed(kv.F1)
				}
			}
		}
	}
	return res
}

// setToCollection is phase 3 of DetSets: turn a reconstructed set into its CECollection AST value.
func (o *SiliconRawCounterexampleObjT) setToCollection(id string, elements rt.Set[string]) *silver.CECollection {
	elemTyp := o.DetASTTypeFromString(srceReplaceAll(id, ".*?<(.*)>.*", "$1"))
	elems := make([]silver.Exp, 0)
	for _, e := range elements.ToSeq() {
		if e != "#undefined" {
			elems = append(elems, silver.CounterexampleValue.Literal(e, elemTyp))
		}
	}
	var value silver.Exp
	if len(elems) == 0 {
		value = silver.NewEmptySet(srceGetOrElseType(elemTyp, silver.InternalTypeObj), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	} else {
		value = silver.NewExplicitSet(elems, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	}
	return silver.NewCECollection(id, value)
}

// DetMultisets defines every multiset that can be extracted in the model. The entries of the multisets still consist of identifiers
// and are not assigned to their actual value. Additionally, not every multiset in the output set will be mentioned
// in the "resolved" CE as only multisets that are used in the method containing the verification error will be mentioned there.
func (o *SiliconRawCounterexampleObjT) DetMultisets(model *silver.Model) []*silver.CECollection {
	seed := o.seedMultisets(model)
	res := o.applyMultisetOperations(model, seed)
	out := make([]*silver.CECollection, 0, res.Len())
	for _, kv := range res.Entries() {
		out = append(out, o.multisetToCollection(kv.F1, kv.F2))
	}
	return out
}

// seedMultisets is phase 1 of DetMultisets: seed `res` (element -> count maps) with the directly-known
// multisets (empty ones, singletons, per-element counts, and cardinality-zero multisets).
func (o *SiliconRawCounterexampleObjT) seedMultisets(model *silver.Model) rt.Map[string, rt.Map[string, int]] {
	res := rt.EmptyMap[string, rt.Map[string, int]]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Multiset_empty" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					res = res.Updated(rt.Str(kv2.F2), rt.EmptyMap[string, int]())
				}
			} else if ce, ok := opValues.(*silver.ConstantEntry); ok && ce.Value() != "false" && ce.Value() != "true" {
				res = res.Updated(ce.Value(), rt.EmptyMap[string, int]())
			}
		}
		if opName == "Multiset_singleton" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					res = res.Updated(rt.Str(kv2.F2), rt.MapOf(rt.T2(rt.Str(kv2.F1[0]), 1)))
				}
			}
		}
		if opName == "Multiset_count" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					if !strings.HasPrefix(rt.Str(kv2.F2), "0") {
						cur := res.GetOrElse(rt.Str(kv2.F1[0]), func() rt.Map[string, int] { return rt.EmptyMap[string, int]() })
						res = res.Updated(rt.Str(kv2.F1[0]), cur.Updated(rt.Str(kv2.F1[1]), srceToInt(rt.Str(kv2.F2))))
					}
				}
			}
		}
		if opName == "Multiset_card" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					if strings.HasPrefix(rt.Str(kv2.F2), "0") {
						res = res.Updated(rt.Str(kv2.F1[0]), rt.EmptyMap[string, int]())
					}
				}
			}
		}
	}
	return res
}

// applyMultisetOperations is phase 2 of DetMultisets: extend seed by applying, to a fixpoint, first
// the element operation (unionone), then the binary operations (union/intersection/difference).
func (o *SiliconRawCounterexampleObjT) applyMultisetOperations(model *silver.Model, seed rt.Map[string, rt.Map[string, int]]) rt.Map[string, rt.Map[string, int]] {
	res := seed
	tempMap := rt.EmptyMap[rt.Tuple2[string, []string], string]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Multiset_unionone" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					tempMap = tempMap.Updated(rt.T2(opName, srceToStringEntries(kv2.F1)), rt.Str(kv2.F2))
				}
			}
		}
	}
	for tempMap.NonEmpty() {
		entries := tempMap.Entries()
		for _, kv := range entries {
			opName, k, v := kv.F1.F1, kv.F1.F2, kv.F2
			if opName == "Multiset_unionone" {
				if x, ok := res.Lookup(k[0]); ok {
					x = x.Updated(k[1], x.GetOrElse(k[1], func() int { return 0 })+1)
					res = res.Updated(v, x)
					tempMap = tempMap.Removed(kv.F1)
				}
			}
		}
	}
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Multiset_union" || opName == "Multiset_difference" || opName == "Multiset_intersection" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					tempMap = tempMap.Updated(rt.T2(opName, srceToStringEntries(kv2.F1)), rt.Str(kv2.F2))
				}
			}
		}
	}
	for tempMap.NonEmpty() {
		entries := tempMap.Entries()
		for _, kv := range entries {
			opName, k, v := kv.F1.F1, kv.F1.F2, kv.F2
			firstMultiset, ok1 := res.Lookup(k[0])
			secondMultiset, ok2 := res.Lookup(k[1])
			if ok1 && ok2 {
				if opName == "Multiset_union" {
					keys := rt.SetOf(firstMultiset.Keys()...).PlusAll(secondMultiset.Keys())
					out := rt.EmptyMap[string, int]()
					for _, key := range keys.ToSeq() {
						out = out.Updated(key, firstMultiset.GetOrElse(key, func() int { return 0 })+secondMultiset.GetOrElse(key, func() int { return 0 }))
					}
					res = res.Updated(v, out)
					tempMap = tempMap.Removed(kv.F1)
				} else if opName == "Multiset_intersection" {
					keys := rt.SetOf(firstMultiset.Keys()...).Intersect(rt.SetOf(secondMultiset.Keys()...))
					out := rt.EmptyMap[string, int]()
					for _, key := range keys.ToSeq() {
						out = out.Updated(key, min(firstMultiset.Get(key).Get(), secondMultiset.Get(key).Get()))
					}
					res = res.Updated(v, out)
					tempMap = tempMap.Removed(kv.F1)
				} else if opName == "Multiset_difference" {
					out := rt.EmptyMap[string, int]()
					for _, e := range firstMultiset.Entries() {
						key, count := e.F1, e.F2
						diff := count - secondMultiset.GetOrElse(key, func() int { return 0 })
						if diff > 0 {
							out = out.Updated(key, diff)
						}
					}
					for _, e := range secondMultiset.Entries() {
						if !firstMultiset.Contains(e.F1) {
							out = out.Updated(e.F1, e.F2)
						}
					}
					res = res.Updated(v, out)
					tempMap = tempMap.Removed(kv.F1)
				}
			}
		}
	}
	return res
}

// multisetToCollection is phase 3 of DetMultisets: turn a reconstructed multiset (element -> count) into its CECollection AST value.
func (o *SiliconRawCounterexampleObjT) multisetToCollection(id string, counts rt.Map[string, int]) *silver.CECollection {
	elemTyp := o.DetASTTypeFromString(srceReplaceAll(id, ".*?<(.*)>.*", "$1"))
	elems := make([]silver.Exp, 0)
	for _, e := range counts.Entries() {
		for i := 0; i < e.F2; i++ {
			elems = append(elems, silver.CounterexampleValue.Literal(e.F1, elemTyp))
		}
	}
	var value silver.Exp
	if len(elems) == 0 {
		value = silver.NewEmptyMultiset(srceGetOrElseType(elemTyp, silver.InternalTypeObj), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	} else {
		value = silver.NewExplicitMultiset(elems, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	}
	return silver.NewCECollection(id, value)
}

// DetMaps reconstructs map values from the model, analogously to DetSets. A map is built up from
// the empty map Map_empty() by a chain of updates Map_update(m, k, v), each of which adds (or
// overwrites) the binding k -> v. The key/value types are taken from the map sort name when
// available (e.g. Map<Int~_Int>), otherwise the key/value literals are inferred.
func (o *SiliconRawCounterexampleObjT) DetMaps(model *silver.Model) []*silver.CECollection {
	seed := o.seedMaps(model)
	res := o.applyMapOperations(model, seed)
	out := make([]*silver.CECollection, 0, res.Len())
	for _, kv := range res.Entries() {
		out = append(out, o.mapToCollection(kv.F1, kv.F2))
	}
	return out
}

// seedMaps is phase 1 of DetMaps: seed empty maps; Map_empty is the empty map for some key/value
// sort, and any map whose cardinality is zero is empty as well.
func (o *SiliconRawCounterexampleObjT) seedMaps(model *silver.Model) rt.Map[string, rt.Map[string, string]] {
	res := rt.EmptyMap[string, rt.Map[string, string]]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Map_empty" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					res = res.Updated(rt.Str(kv2.F2), rt.EmptyMap[string, string]())
				}
			} else if ce, ok := opValues.(*silver.ConstantEntry); ok && ce.Value() != "false" && ce.Value() != "true" {
				res = res.Updated(ce.Value(), rt.EmptyMap[string, string]())
			}
		}
		if opName == "Map_card" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					if strings.HasPrefix(rt.Str(kv2.F2), "0") {
						res = res.Updated(rt.Str(kv2.F1[0]), rt.EmptyMap[string, string]())
					}
				}
			}
		}
	}
	return res
}

// applyMapOperations is phase 2 of DetMaps: build up the maps. First apply the update chain
// Map_update(base, key, value) to a fixpoint (a result map becomes known as soon as its base map
// is), then reconstruct any maps that are not built from an update chain (e.g. a bare parameter
// constrained only via m[k] == v / k in domain(m)), analogously to partial sets: the domain
// Map_domain(m) is a set whose members come from Set_in facts, and for each such key Map_apply(m, k)
// gives the value; only keys that are both in the domain and have a known value are shown.
func (o *SiliconRawCounterexampleObjT) applyMapOperations(model *silver.Model, seed rt.Map[string, rt.Map[string, string]]) rt.Map[string, rt.Map[string, string]] {
	res := seed
	tempMap := rt.EmptyMap[[]string, string]()
	for _, kv := range srceModelEntries(model) {
		opName, opValues := kv.F1, kv.F2
		if opName == "Map_update" {
			if opts, ok := srceMapEntryOptions(opValues); ok {
				for _, kv2 := range opts {
					tempMap = tempMap.Updated(srceToStringEntries(kv2.F1), rt.Str(kv2.F2))
				}
			}
		}
	}
	progress := true
	for tempMap.NonEmpty() && progress {
		progress = false
		entries := tempMap.Entries()
		for _, kv := range entries {
			k, v := kv.F1, kv.F2
			if base, ok := res.Lookup(k[0]); ok {
				res = res.Updated(v, base.Updated(k[1], k[2]))
				tempMap = tempMap.Removed(k)
				progress = true
			}
		}
	}
	mapDomain := rt.EmptyMap[string, string]()
	if me, ok := model.Entries().Get("Map_domain").Unpack(); ok {
		if m, isMap := me.(*silver.MapEntry); isMap {
			for _, kv := range m.Options().Entries() {
				if len(kv.F1) > 0 {
					mapDomain = mapDomain.Updated(rt.Str(kv.F1[0]), rt.Str(kv.F2))
				}
			}
		}
	}
	if mapDomain.NonEmpty() {
		setMembers := rt.EmptyMap[string, rt.Set[string]]()
		if me, ok := model.Entries().Get("Set_in").Unpack(); ok {
			if m, isMap := me.(*silver.MapEntry); isMap {
				for _, kv := range m.Options().Entries() {
					if rt.Str(kv.F2) == "true" && len(kv.F1) >= 2 {
						existing := setMembers.GetOrElse(rt.Str(kv.F1[1]), func() rt.Set[string] { return rt.EmptySet[string]() })
						setMembers = setMembers.Updated(rt.Str(kv.F1[1]), existing.Plus(rt.Str(kv.F1[0])))
					}
				}
			}
		}
		mapApply := rt.EmptyMap[rt.Tuple2[string, string], string]()
		if me, ok := model.Entries().Get("Map_apply").Unpack(); ok {
			if m, isMap := me.(*silver.MapEntry); isMap {
				for _, kv := range m.Options().Entries() {
					if len(kv.F1) >= 2 {
						mapApply = mapApply.Updated(rt.T2(rt.Str(kv.F1[0]), rt.Str(kv.F1[1])), rt.Str(kv.F2))
					}
				}
			}
		}
		for _, kv := range mapDomain.Entries() {
			mapId, domainSetId := kv.F1, kv.F2
			if res.Contains(mapId) {
				continue
			}
			entries := rt.EmptyMap[string, string]()
			for _, key := range setMembers.GetOrElse(domainSetId, func() rt.Set[string] { return rt.EmptySet[string]() }).ToSeq() {
				if value, ok := mapApply.Lookup(rt.T2(mapId, key)); ok {
					entries = entries.Updated(key, value)
				}
			}
			res = res.Updated(mapId, entries)
		}
	}
	return res
}

// mapToCollection is phase 3 of DetMaps: turn a reconstructed map (key -> value) into its CECollection AST value.
func (o *SiliconRawCounterexampleObjT) mapToCollection(id string, entries rt.Map[string, string]) *silver.CECollection {
	keyTyp, valueTyp := o.DetMapTypesFromString(srceReplaceAll(id, ".*?<(.*)>.*", "$1"))
	maplets := make([]silver.Exp, 0, entries.Len())
	for _, kv := range entries.Entries() {
		maplets = append(maplets, silver.NewMaplet(
			silver.CounterexampleValue.Literal(kv.F1, keyTyp),
			silver.CounterexampleValue.Literal(kv.F2, valueTyp),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	var value silver.Exp
	if len(maplets) == 0 {
		value = silver.NewEmptyMap(srceGetOrElseType(keyTyp, silver.InternalTypeObj), srceGetOrElseType(valueTyp, silver.InternalTypeObj),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	} else {
		value = silver.NewExplicitMap(maplets, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	}
	return silver.NewCECollection(id, value)
}

// DetMapTypesFromString splits the inner part of a map sort name (e.g. Int~_Int) into its key and
// value types at the top-level ~_ separator, ignoring ~_ that occurs inside nested type arguments.
// Returns (None, None) when the types cannot be determined (e.g. Boogie value ids that carry no type).
func (o *SiliconRawCounterexampleObjT) DetMapTypesFromString(inner string) (rt.Option[silver.Type], rt.Option[silver.Type]) {
	depth := 0
	i := 0
	for i+1 < len(inner) {
		switch inner[i] {
		case '<', '[':
			depth += 1
		case '>', ']':
			depth -= 1
		case '~':
			if depth == 0 && inner[i+1] == '_' {
				return o.DetASTTypeFromString(inner[:i]), o.DetASTTypeFromString(inner[i+2:])
			}
		}
		i += 1
	}
	return rt.None[silver.Type](), rt.None[silver.Type]()
}

// DetASTTypeFromString translates a string identifier to an actual AST Viper Type.
func (o *SiliconRawCounterexampleObjT) DetASTTypeFromString(typ string) rt.Option[silver.Type] {
	switch typ {
	case "Int":
		return rt.Some[silver.Type](silver.Int)
	case "Bool":
		return rt.Some[silver.Type](silver.Bool)
	case "Perm":
		return rt.Some[silver.Type](silver.Perm)
	case "Ref":
		return rt.Some[silver.Type](silver.Ref)
	default:
		return rt.None[silver.Type]()
	}
}

// srceCommonRatToCounterexRat converts viper.silver.utility.Common.Rational (as in LitPermEntry)
// to viper.silver.verifier.Rational (as used by counterexamples).
func srceCommonRatToCounterexRat(p *silver.Common_Rational) *silver.Rational {
	return silver.NewRational(p.Numerator(), p.Denominator())
}

// srceRationalZero is Rational.zero.
func srceRationalZero() *silver.Rational { return silver.Counterexample_RationalObj.Zero() }

// srceRationalPlus is Rational.+.
func srceRationalPlus(a, b *silver.Rational) *silver.Rational { return a.Plus(b) }

// srceRationalGt is Rational.> : compare > 0.
func srceRationalGt(a, b *silver.Rational) bool { return a.Compare(b) > 0 }

// DetHeap transforms the Heap Chunks to their Viper heap types.
func (o *SiliconRawCounterexampleObjT) DetHeap(model *silver.Model, h []Chunk, predByName rt.Map[string, *silver.Predicate]) rt.Set[*silver.RawHeapEntry] {
	heap := rt.EmptySet[*silver.RawHeapEntry]()
	// Quantified field permissions are computed per receiver and summed across all quantified
	// field chunks for the same (receiver, field) location, so that e.g. two separate quantified
	// permissions covering the same location report their combined permission amount.
	qpFields := rt.NewMutMap[rt.Tuple2[string, string], rt.Tuple2[*silver.Rational, string]]()
	// Quantified predicate permissions are likewise computed per argument tuple and summed across
	// all quantified predicate chunks for the same (predicate, arguments) instance.
	qpPreds := rt.NewMutMap[rt.Tuple2[string, []string], *silver.Rational]()
	// Quantified magic wand instances, summed per (wand id, arguments) like quantified predicates.
	qpWands := rt.NewMutMap[rt.Tuple2[string, []string], *silver.Rational]()
	for _, ch := range h {
		switch c := ch.(type) {
		case *BasicChunk:
			if c.ResourceID() == FieldID {
				heap = heap.Plus(o.DetField(model, c))
			} else if c.ResourceID() == PredicateID {
				heap = heap.Plus(o.DetPredicate(model, c, predByName))
			} else {
				fmt.Println("This Basic Chunk couldn't be matched as a CE heap entry!")
			}
		case *QuantifiedFieldChunk:
			for _, e := range o.DetQPFieldEntries(c, model) {
				recv, value, perm := e.F1, e.F2, e.F3
				key := rt.T2(recv, c.Id().(*BasicChunkIdentifier).Name())
				summedPerm := srceRationalPlus(srceRationalZero(), perm)
				knownValue := value
				if prev, ok := qpFields.Lookup(key); ok {
					summedPerm = srceRationalPlus(prev.F1, perm)
					if prev.F2 != "#undefined" {
						knownValue = prev.F2
					}
				}
				qpFields.Put(key, rt.T2(summedPerm, knownValue))
			}
		case *QuantifiedPredicateChunk:
			for _, e := range o.DetQPArgEntries(c.QuantifiedVars(), c.Invs(), c.SingletonArguments(), c.Perm(), model) {
				args, perm := e.F1, e.F2
				key := rt.T2(c.Id().(*BasicChunkIdentifier).Name(), args)
				prev := srceRationalZero()
				if p, ok := qpPreds.Lookup(key); ok {
					prev = p
				}
				qpPreds.Put(key, srceRationalPlus(prev, perm))
			}
		case *MagicWandChunk:
			heap = heap.Plus(o.DetMagicWand(model, c))
		case *QuantifiedMagicWandChunk:
			for _, e := range o.DetQPArgEntries(c.QuantifiedVars(), c.Invs(), c.SingletonArguments(), c.Perm(), model) {
				args, perm := e.F1, e.F2
				key := rt.T2(rt.Str(c.Id()), args)
				prev := srceRationalZero()
				if p, ok := qpWands.Lookup(key); ok {
					prev = p
				}
				qpWands.Put(key, srceRationalPlus(prev, perm))
			}
		default:
			panic(rt.NewMatchError(ch))
		}
	}
	for _, kv := range qpFields.Entries() {
		recv, field := kv.F1.F1, kv.F1.F2
		perm, value := kv.F2.F1, kv.F2.F2
		heap = heap.Plus(silver.NewRawHeapEntry([]string{recv}, []string{field}, value,
			rt.Some(perm), silver.QPFieldType, rt.None[rt.Map[silver.Exp, silver.ModelEntry]]()))
	}
	for _, kv := range qpPreds.Entries() {
		predName, args := kv.F1.F1, kv.F1.F2
		heap = heap.Plus(silver.NewRawHeapEntry([]string{predName}, args, "#undefined",
			rt.Some(kv.F2), silver.QPPredicateType, rt.None[rt.Map[silver.Exp, silver.ModelEntry]]()))
	}
	for _, kv := range qpWands.Entries() {
		wandId, args := kv.F1.F1, kv.F1.F2
		heap = heap.Plus(silver.NewRawHeapEntry([]string{wandId}, args, "#undefined",
			rt.Some(kv.F2), silver.QPMagicWandType, rt.None[rt.Map[silver.Exp, silver.ModelEntry]]()))
	}
	return heap
}

// srceInvFunctionNames collects the names of inv.inverses ++ inv.images of each InverseFunctions.
func srceInvFunctionNames(invs []*InverseFunctions) []string {
	out := make([]string, 0)
	for _, i := range invs {
		for _, t := range rt.Concat(i.Inverses(), i.Images()) {
			out = append(out, rt.Str(t.Id()))
		}
	}
	return out
}

// DetQPFieldEntries extracts, for a single quantified field chunk, the concrete
// (receiver, value, permission) triples it contributes to the counterexample. Candidate receivers
// are the argument values for which the SMT model instantiated the chunk's inverse/image
// functions; for each such receiver r the chunk's permission term is evaluated with the
// quantified variable bound to r.
func (o *SiliconRawCounterexampleObjT) DetQPFieldEntries(c *QuantifiedFieldChunk, model *silver.Model) []rt.Tuple3[string, string, *silver.Rational] {
	qvar := c.QuantifiedVars()[0]
	// Candidate receivers are the argument values for which the model instantiated the chunk's
	// inverse/image functions (the receiver is the last argument of each such application).
	invImgNames := srceInvFunctionNames(c.Invs())
	receivers := rt.EmptySet[string]()
	for _, fn := range invImgNames {
		if me, ok := model.Entries().Get(fn).Unpack(); ok {
			if m, isMap := me.(*silver.MapEntry); isMap {
				for _, kv := range m.Options().Entries() {
					if len(kv.F1) > 0 {
						receivers = receivers.Plus(rt.Str(kv.F1[len(kv.F1)-1]))
					}
				}
			}
		}
	}
	if receivers.IsEmpty() {
		if rcvr, ok := c.SingletonRcvr().Unpack(); ok {
			receivers = receivers.Plus(rt.Str(ConverterObj.EvaluateTerm(rcvr, model, rt.EmptyMap[*Var, ExtractedModelEntry]()).AsValueEntry()))
		}
	}
	out := make([]rt.Tuple3[string, string, *silver.Rational], 0)
	for _, r := range receivers.ToSeq() {
		env := rt.MapOf(rt.T2(qvar, ExtractedModelEntry(NewUnprocessedModelEntry(silver.NewConstantEntry(r)))))
		if p, ok := ConverterObj.EvaluateTerm(c.Perm(), model, env).(*LitPermEntry); ok {
			perm := srceCommonRatToCounterexRat(p.Value())
			if srceRationalGt(perm, srceRationalZero()) {
				value := "#undefined"
				e := ConverterObj.EvaluateTerm(c.ValueAt2(qvar), model, env)
				if _, isOther := e.(*OtherEntry); !isOther {
					value = e.String()
				}
				out = append(out, rt.T3(r, value, perm))
			}
		}
	}
	return out
}

// DetQPArgEntries extracts, for a single quantified predicate or magic wand chunk, the
// (arguments, permission) pairs it contributes. Candidate argument tuples are the keys for which
// the model instantiated the chunk's inverse/image functions; for each tuple the chunk's
// permission term is evaluated with the quantified variables bound to the tuple's values.
// Predicates and magic wands share this logic because both are identified by an argument tuple
// (unlike fields, which also carry a value, see DetQPFieldEntries).
func (o *SiliconRawCounterexampleObjT) DetQPArgEntries(quantifiedVars []*Var, invs []*InverseFunctions,
	singletonArguments rt.Option[[]Term], perm Term, model *silver.Model) []rt.Tuple2[[]string, *silver.Rational] {
	invImgNames := srceInvFunctionNames(invs)
	argTuples := rt.EmptySet[[]string]()
	for _, fn := range invImgNames {
		if me, ok := model.Entries().Get(fn).Unpack(); ok {
			if m, isMap := me.(*silver.MapEntry); isMap {
				for _, kv := range m.Options().Entries() {
					argTuples = argTuples.Plus(srceToStringEntries(kv.F1))
				}
			}
		}
	}
	if argTuples.IsEmpty() {
		if sa, ok := singletonArguments.Unpack(); ok {
			t := make([]string, 0, len(sa))
			for _, x := range sa {
				t = append(t, rt.Str(ConverterObj.EvaluateTerm(x, model, rt.EmptyMap[*Var, ExtractedModelEntry]()).AsValueEntry()))
			}
			argTuples = argTuples.Plus(t)
		}
	}
	out := make([]rt.Tuple2[[]string, *silver.Rational], 0)
	for _, tuple := range argTuples.ToSeq() {
		if len(tuple) < len(quantifiedVars) {
			continue
		}
		pairs := make([]rt.Tuple2[*Var, ExtractedModelEntry], 0, len(quantifiedVars))
		for i, qv := range quantifiedVars {
			pairs = append(pairs, rt.T2(qv, ExtractedModelEntry(NewUnprocessedModelEntry(silver.NewConstantEntry(tuple[i])))))
		}
		env := rt.MapOf(pairs...)
		if p, ok := ConverterObj.EvaluateTerm(perm, model, env).(*LitPermEntry); ok {
			pr := srceCommonRatToCounterexRat(p.Value())
			if srceRationalGt(pr, srceRationalZero()) {
				out = append(out, rt.T2(rt.Take(tuple, len(quantifiedVars)), pr))
			}
		}
	}
	return out
}

// DetField builds the RawHeapEntry for a basic field chunk.
func (o *SiliconRawCounterexampleObjT) DetField(model *silver.Model, chunk *BasicChunk) *silver.RawHeapEntry {
	recvVar := rt.Str(ConverterObj.EvaluateTerm(chunk.Args()[0], model, rt.EmptyMap[*Var, ExtractedModelEntry]()))
	fieldName := chunk.Id().(*BasicChunkIdentifier).Name()
	// A field whose value the model does not determine (e.g. the opaque snapshot of a field obtained
	// by applying a magic wand) evaluates to an OtherEntry; report it as the "#undefined" placeholder
	// rather than leaking the internal term (e.g. "SortWrapper(First(Second(...))) [unapplicable]").
	value := "#undefined"
	e := ConverterObj.EvaluateTerm(chunk.Snap(), model, rt.EmptyMap[*Var, ExtractedModelEntry]())
	if _, isOther := e.(*OtherEntry); !isOther {
		value = e.String()
	}
	perm := o.EvalPerm(chunk.Perm(), model)
	return silver.NewRawHeapEntry([]string{recvVar}, []string{fieldName}, value, perm, silver.FieldType,
		rt.None[rt.Map[silver.Exp, silver.ModelEntry]]())
}

// DetPredicate builds the RawHeapEntry for a basic predicate chunk.
func (o *SiliconRawCounterexampleObjT) DetPredicate(model *silver.Model, chunk *BasicChunk, predByName rt.Map[string, *silver.Predicate]) *silver.RawHeapEntry {
	predName := chunk.Id().(*BasicChunkIdentifier).Name()
	references := make([]ExtractedModelEntry, 0, len(chunk.Args()))
	for _, x := range chunk.Args() {
		references = append(references, ConverterObj.EvaluateTerm(x, model, rt.EmptyMap[*Var, ExtractedModelEntry]()))
	}
	var astPred rt.Option[*silver.Predicate] = rt.None[*silver.Predicate]()
	if p, ok := predByName.Lookup(predName); ok {
		astPred = rt.Some(p)
	}
	insidePredicateMap := o.EvalInsidePredicate(chunk.Snap(), astPred, model)
	perm := o.EvalPerm(chunk.Perm(), model)
	refs := make([]string, 0, len(references))
	for _, x := range references {
		refs = append(refs, x.String())
	}
	return silver.NewRawHeapEntry([]string{predName}, refs, chunk.Snap().String(), perm, silver.PredicateType,
		rt.Some(insidePredicateMap))
}

/**
 * Recovers the values of the fields held *inside* a (non-abstract) predicate from its snapshot.
 *
 * Silicon builds a predicate's snapshot from the body's top-level conjuncts, folded right-
 * associatively into a tree of Combines (see Consumer.consumeTlcs): conjunct i of n
 * sits at First(Second^i(snap)), or at Second^(n-1)(snap) for the last one. A field access
 * e.field contributes its value wrapped into the snapshot sort, so the value is recovered by
 * evaluating SortWrapper(subSnapshot, sortOf(field)). A $Snap.unit leaf does not mean the
 * value is missing: $SnapToT($Snap.unit) still denotes the field's value.
 */
func (o *SiliconRawCounterexampleObjT) EvalInsidePredicate(snap Term, astPred rt.Option[*silver.Predicate], model *silver.Model) rt.Map[silver.Exp, silver.ModelEntry] {
	if pred, ok := astPred.Unpack(); ok && !pred.IsAbstract() {
		if body, ok := pred.Body().Unpack(); ok {
			return o.CollectInsideValues(body, snap, model, rt.EmptyMap[silver.Exp, silver.ModelEntry]())
		}
	}
	return rt.EmptyMap[silver.Exp, silver.ModelEntry]()
}

/**
 * Walks a predicate body (or a sub-assertion of it) alongside the snapshot term that represents
 * it, collecting the value of every accessible field. Conjunctions descend into the Combine
 * tree; conditionals and implications follow the branch selected by the values gathered so far.
 */
func (o *SiliconRawCounterexampleObjT) CollectInsideValues(assertion silver.Exp, snap Term, model *silver.Model,
	acc rt.Map[silver.Exp, silver.ModelEntry]) rt.Map[silver.Exp, silver.ModelEntry] {
	conjuncts := assertion.TopLevelConjuncts()
	if len(conjuncts) > 1 {
		lookup := acc
		for idx, conjunct := range conjuncts {
			lookup = o.CollectInsideValues(conjunct, o.SnapshotAt(snap, idx, len(conjuncts)), model, lookup)
		}
		return lookup
	}
	switch a := assertion.(type) {
	case *silver.FieldAccessPredicate:
		// The field's value is the snapshot at this point read back at the field's sort. If the
		// snapshot collapsed to an atomic value the surrounding tree cannot be navigated (there is
		// no model function for $Snap.first/second), so the value is genuinely not recoverable.
		fa, isFA := a.Loc().(*silver.FieldAccess)
		if !isFA {
			return acc
		}
		entry := ConverterObj.EvaluateTerm(SortWrapperObj.Apply(rt.T2(snap, o.SymbolConverter().ToSort(fa.Field().Typ()))), model,
			rt.EmptyMap[*Var, ExtractedModelEntry]())
		var value silver.ValueEntry
		if _, isOther := entry.(*OtherEntry); isOther {
			value = silver.NewConstantEntry("#undefined")
		} else {
			value = entry.AsValueEntry()
		}
		return acc.Updated(fa, silver.ModelEntry(value))
	case *silver.Implies:
		if o.BodyConditionHolds(a.Left(), acc) {
			return o.CollectInsideValues(a.Right(), snap, model, acc)
		}
		return acc
	case *silver.CondExp:
		if o.BodyConditionHolds(a.Cond(), acc) {
			return o.CollectInsideValues(a.Thn(), snap, model, acc)
		}
		return o.CollectInsideValues(a.Els(), snap, model, acc)
	default:
		return acc // a pure conjunct contributes $Snap.unit and no field value
	}
}

/**
 * The snapshot subterm for conjunct idx of total, given the snapshot snap of the whole
 * (right-associatively combined) conjunction. See EvalInsidePredicate.
 */
func (o *SiliconRawCounterexampleObjT) SnapshotAt(snap Term, idx int, total int) Term {
	tail := snap
	for i := 0; i < idx; i++ {
		tail = SecondObj.Apply(tail)
	}
	if idx == total-1 {
		return tail
	}
	return FirstObj.Apply(tail)
}

func (o *SiliconRawCounterexampleObjT) BodyConditionHolds(exp silver.Exp, lookup rt.Map[silver.Exp, silver.ModelEntry]) bool {
	switch e := exp.(type) {
	case *silver.NeCmp:
		left := lookup.GetOrElse(e.Left(), func() silver.ModelEntry { return silver.NewConstantEntry(e.Left().String()) })
		right := lookup.GetOrElse(e.Right(), func() silver.ModelEntry { return silver.NewConstantEntry(e.Right().String()) })
		return !strings.EqualFold(rt.Str(left), rt.Str(right))
	case *silver.EqCmp:
		left := lookup.GetOrElse(e.Left(), func() silver.ModelEntry { return silver.NewConstantEntry(e.Left().String()) })
		right := lookup.GetOrElse(e.Right(), func() silver.ModelEntry { return silver.NewConstantEntry(e.Right().String()) })
		return strings.EqualFold(rt.Str(left), rt.Str(right))
	default:
		return false
	}
}

// DetMagicWand builds the RawHeapEntry for a magic wand chunk.
func (o *SiliconRawCounterexampleObjT) DetMagicWand(model *silver.Model, chunk *MagicWandChunk) *silver.RawHeapEntry {
	name := rt.Str(chunk.Id())
	args := []string{}
	for _, x := range chunk.Args() {
		tempArg := ConverterObj.EvaluateTerm(x, model, rt.EmptyMap[*Var, ExtractedModelEntry]())
		arg := tempArg.String()
		if _, isOther := tempArg.(*OtherEntry); isOther {
			// evaluateTerm handles the argument sorts directly; the only remaining special case is a
			// permission-sorted argument, whose rational value we render explicitly.
			if p, ok := o.EvalPerm(x, model).Unpack(); ok {
				arg = p.String()
			} else {
				arg = x.String()
			}
		}
		args = append(args, arg)
	}
	perm := o.EvalPerm(chunk.Perm(), model)
	return silver.NewRawHeapEntry([]string{name}, args, "#undefined", perm, silver.MagicWandType,
		rt.None[rt.Map[silver.Exp, silver.ModelEntry]]())
}

/**
 * Evaluates a permission-sorted term to a rational by delegating to the shared term evaluator
 * (Converter.evaluateTerm).
 */
func (o *SiliconRawCounterexampleObjT) EvalPerm(value Term, model *silver.Model) rt.Option[*silver.Rational] {
	if r, ok := ConverterObj.EvaluateTerm(value, model, rt.EmptyMap[*Var, ExtractedModelEntry]()).(*LitPermEntry); ok {
		return rt.Some(srceCommonRatToCounterexRat(r.Value()))
	}
	return rt.None[*silver.Rational]()
}

func (o *SiliconRawCounterexampleObjT) Termconverter() TermConverter[string, string, string] {
	return o.termconverter.Get(func() TermConverter[string, string, string] {
		conv := NewTermToSMTLib2Converter()
		conv.Start()
		return conv
	})
}

func (o *SiliconRawCounterexampleObjT) SymbolConverter() SymbolConverter {
	return o.symbolConverter.Get(func() SymbolConverter { return NewDefaultSymbolConverter() })
}

func (o *SiliconRawCounterexampleObjT) SnapUnitId() string {
	return o.snapUnitId.Get(func() string { return o.Termconverter().Convert(UnitObj) })
}

func (o *SiliconRawCounterexampleObjT) NullRefId() string {
	return o.nullRefId.Get(func() string { return o.Termconverter().Convert(NullObj) })
}

/**
 * Extracts domains from a program. Only the ones that are used in the program... no generics.
 * It also extracts all instances (translates the generics to concrete values).
 */
func (o *SiliconRawCounterexampleObjT) GetAllDomains(model *silver.Model, program *silver.Program) []*silver.BasicDomainEntry {
	domains := silver.Node_DeepCollect(program, func(n silver.Node) (*silver.Domain, bool) {
		d, ok := n.(*silver.Domain)
		return d, ok
	})
	// find all definitive type instances
	concreteRaw := make([]rt.Tuple2[string, rt.Map[*silver.TypeVar, silver.Type]], 0)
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
		concreteRaw = append(concreteRaw, n.(rt.Tuple2[string, rt.Map[*silver.TypeVar, silver.Type]]))
	}
	// make sure we have all possible mappings without duplicates
	concreteDomains := rt.SetOf(rt.FilterNot(concreteRaw, func(x rt.Tuple2[string, rt.Map[*silver.TypeVar, silver.Type]]) bool {
		return rt.Exists(x.F2.Values(), func(y silver.Type) bool {
			_, isTV := y.(*silver.TypeVar)
			return isTV
		})
	})...)
	type domPair struct {
		dom  *silver.Domain
		tmap rt.Map[*silver.TypeVar, silver.Type]
	}
	doms := make([]domPair, 0)
	for _, x := range domains {
		if len(x.TypVars()) == 0 {
			doms = append(doms, domPair{x, rt.EmptyMap[*silver.TypeVar, silver.Type]()})
		} else {
			for _, y := range concreteDomains.ToSeq() {
				if y.F1 == x.Name() {
					doms = append(doms, domPair{x, y.F2})
				}
			}
		}
	}
	domainEntries := make([]*silver.BasicDomainEntry, 0)
	for _, dp := range doms {
		dom, typeMap := dp.dom, dp.tmap
		var types []silver.Type
		func() {
			defer func() {
				if recover() != nil {
					types = nil
				}
			}()
			types = make([]silver.Type, 0, len(dom.TypVars()))
			for _, tv := range dom.TypVars() {
				types = append(types, typeMap.Apply(tv))
			}
		}()
		translatedFunctions := make([]*silver.BasicFunctionEntry, 0, len(dom.Functions()))
		for _, y := range dom.Functions() {
			translatedFunctions = append(translatedFunctions, o.DetFunction(model, y, typeMap, program, false))
		}
		domainEntries = rt.Prepend(silver.NewBasicDomainEntry(dom.Name(), types, translatedFunctions), domainEntries)
	}
	return domainEntries
}

/**
 * Extract all the functions occuring inside of a domain.
 */
func (o *SiliconRawCounterexampleObjT) GetAllFunctions(model *silver.Model, program *silver.Program) []*silver.BasicFunctionEntry {
	funcs := silver.Node_DeepCollect(program, func(n silver.Node) (*silver.Function, bool) {
		f, ok := n.(*silver.Function)
		return f, ok
	})
	out := make([]*silver.BasicFunctionEntry, 0, len(funcs))
	for _, x := range funcs {
		out = append(out, o.DetFunction(model, x, rt.EmptyMap[*silver.TypeVar, silver.Type](), program, true))
	}
	return out
}

/**
 * Determine all the inputs and outputs combinations of a function occruing the counterexample model.
 */
func (o *SiliconRawCounterexampleObjT) DetFunction(model *silver.Model, func_ silver.FuncLike,
	genmap rt.Map[*silver.TypeVar, silver.Type], program *silver.Program, hd bool) *silver.BasicFunctionEntry {
	toSort := func(typ silver.Type) rt.Either[error, Sort] {
		var res rt.Either[error, Sort]
		func() {
			defer func() {
				if r := recover(); r != nil {
					res = rt.Left[error, Sort](rt.NewRuntimeException(rt.Str(r)))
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
	argTyp := make([]silver.Type, 0, len(func_.FormalArgs()))
	for _, x := range func_.FormalArgs() {
		argTyp = append(argTyp, x.Typ())
	}
	keys := model.Entries().Keys()
	argSortErrors := make([]string, 0)
	argSort := make([]Sort, 0)
	for _, x := range func_.FormalArgs() {
		argT := x.Typ()
		r := toSortWithSubstitutions(argT, fmt.Sprintf("typeError in arg type %s", rt.Str(argT)))
		if r.IsRight() {
			argSort = append(argSort, r.RightGet())
		} else {
			argSortErrors = append(argSortErrors, r.LeftGet())
		}
	}
	if len(argSortErrors) > 0 {
		return silver.NewBasicFunctionEntry("ERROR", argTyp, resTyp, rt.EmptyMap[[]string, string](),
			fmt.Sprintf("%s %s", fname, argSortErrors[0]))
	}
	resSortE := toSortWithSubstitutions(resTyp, fmt.Sprintf("typeError in return type %s", rt.Str(resTyp)))
	if resSortE.IsLeft() {
		return silver.NewBasicFunctionEntry("ERROR", argTyp, resTyp, rt.EmptyMap[[]string, string](),
			fmt.Sprintf("%s %s", fname, resSortE.LeftGet()))
	}
	resSort := resSortE.RightGet()
	var smtfunc Identifier
	switch t := func_.(type) {
	case *silver.Function:
		smtfunc = o.SymbolConverter().ToFunction3(t, program).Id()
	case *silver.DomainFunc:
		if silver.BackendFunc.Unapply(t).IsDefined() {
			smtfunc = o.SymbolConverter().ToFunction(t, program).Id()
		} else {
			smtfunc = o.SymbolConverter().ToFunction2(t, rt.Append(argSort, resSort), program).Id()
		}
	default:
		panic(rt.NewMatchError(func_))
	}
	kek := strings.NewReplacer("[", "<", "]", ">", ", ", "~_").Replace(rt.Str(smtfunc))
	modelfname := ""
	found := false
	for _, k := range keys {
		if strings.Contains(k, fname+"%limited") {
			modelfname = k
			found = true
			break
		}
	}
	if !found {
		for _, k := range keys {
			if k == fname {
				modelfname = k
				found = true
				break
			}
		}
	}
	if !found {
		for _, k := range keys {
			if k == kek {
				modelfname = k
				found = true
				break
			}
		}
	}
	if !found {
		return silver.NewBasicFunctionEntry("ERROR", argTyp, resTyp, rt.EmptyMap[[]string, string](),
			fmt.Sprintf("%s model function not found", fname))
	}
	heapStateList := rt.NewMutMap[silver.ValueEntry, string]()
	heapStateCounter := 0
	getTranslatedEntry := func(x silver.ValueEntry) string {
		if strings.HasPrefix(rt.Str(x), "$") {
			if v, ok := heapStateList.Lookup(x); ok {
				return v
			}
			heapStateName := "Heap@" + strconv.Itoa(heapStateCounter)
			heapStateCounter += 1
			heapStateList.Put(x, heapStateName)
			return heapStateName
		}
		return rt.Str(x)
	}
	if me, ok := model.Entries().Get(modelfname).Unpack(); ok {
		switch m := me.(type) {
		case *silver.MapEntry:
			options := rt.EmptyMap[[]string, string]()
			if hd {
				for _, kv := range m.Options().Entries() {
					temp := make([]string, 0, len(kv.F1)-1)
					for _, x := range kv.F1[1:] {
						if v, ok := heapStateList.Lookup(x); ok {
							temp = append(temp, v)
						} else {
							temp = append(temp, rt.Str(x))
						}
					}
					key := rt.Prepend(getTranslatedEntry(kv.F1[0]), temp)
					options = options.Updated(key, rt.Str(kv.F2))
				}
			} else {
				for _, kv := range m.Options().Entries() {
					temp := make([]string, 0, len(kv.F1))
					for _, x := range kv.F1 {
						if v, ok := heapStateList.Lookup(x); ok {
							temp = append(temp, v)
						} else {
							temp = append(temp, rt.Str(x))
						}
					}
					options = options.Updated(temp, rt.Str(kv.F2))
				}
			}
			return silver.NewBasicFunctionEntry(fname, argTyp, resTyp, options, rt.Str(m.Default()))
		case *silver.ConstantEntry:
			return silver.NewBasicFunctionEntry(fname, argTyp, resTyp, rt.EmptyMap[[]string, string](), m.Value())
		case *silver.ApplicationEntry:
			return silver.NewBasicFunctionEntry(fname, argTyp, resTyp, rt.EmptyMap[[]string, string](),
				silver.NewApplicationEntry(m.Name(), m.Arguments()).String())
		default:
			return silver.NewBasicFunctionEntry(fname, argTyp, resTyp, rt.EmptyMap[[]string, string](), rt.Str(me))
		}
	}
	return silver.NewBasicFunctionEntry(fname, argTyp, resTyp, rt.EmptyMap[[]string, string](), "#undefined")
}

// SiliconResolvedCounterexampleObjT is the companion object SiliconResolvedCounterexample.
type SiliconResolvedCounterexampleObjT struct{ _ byte }

var SiliconResolvedCounterexampleObj = &SiliconResolvedCounterexampleObjT{}

/**
 * Combine a local variable with its ast node.
 */
func (o *SiliconResolvedCounterexampleObjT) DetStore(store Store, variables []*silver.CEVariable,
	collections []*silver.CECollection) (*silver.StoreCounterexample, rt.Map[string, rt.Tuple2[string, int]]) {
	refOccurences := rt.EmptyMap[string, rt.Tuple2[string, int]]()
	ans := make([]*silver.StoreEntry, 0)
	for _, kv := range store.Values().Entries() {
		k := kv.F1
		for _, vari := range variables {
			if k.Name() == vari.Name() {
				if rt.Equal(k.Typ(), silver.Ref) {
					vKey := vari.Value().String()
					if prev, ok := refOccurences.Lookup(vKey); ok {
						if prev.F1 != k.Name() {
							refOccurences = refOccurences.Updated(vKey, rt.T2(k.Name(), prev.F2+1))
						}
					} else {
						refOccurences = refOccurences.Updated(vKey, rt.T2(k.Name(), 1))
					}
				}
				found := false
				for _, coll := range collections {
					if vari.Value().String() == coll.Id() {
						ans = rt.Prepend(silver.NewStoreEntry(k, coll.Value()), ans)
						found = true
					}
				}
				if !found {
					ans = rt.Prepend(silver.NewStoreEntry(k, vari.Value()), ans)
				}
			}
		}
	}
	return silver.NewStoreCounterexample(ans), refOccurences
}

/**
 * Match the collection type for the "resolved" CE.
 */
func (o *SiliconResolvedCounterexampleObjT) DetTranslationMap(variables []*silver.CEVariable,
	collections []*silver.CECollection, fields rt.Map[string, rt.Tuple2[string, int]]) rt.Map[string, string] {
	namesTranslation := rt.EmptyMap[string, string]()
	for _, vari := range variables {
		for _, coll := range collections {
			if coll.Id() == vari.Value().String() {
				suffix := ""
				if typ, ok := vari.Typ().Unpack(); ok {
					switch typ.(type) {
					case *silver.SeqType:
						suffix = " (Seq)"
					case *silver.SetType:
						suffix = " (Set)"
					case *silver.MultisetType:
						suffix = " (MultiSet)"
					}
				}
				namesTranslation = namesTranslation.Updated(coll.Id(), vari.Name()+suffix)
				break
			}
		}
	}
	for _, kv := range fields.Entries() {
		if kv.F2.F2 == 1 {
			namesTranslation = namesTranslation.Updated(kv.F1, kv.F2.F1)
		}
	}
	return namesTranslation
}

/**
 * Match heap resources to their ast node and translate all identifiers (for fields and references)
 */
func (o *SiliconResolvedCounterexampleObjT) DetHeap(basicHeap *silver.RawHeap, program *silver.Program,
	collections []*silver.CECollection, translNames rt.Map[string, string], model *silver.Model) *silver.HeapCounterexample {
	ans := make([]rt.Tuple2[silver.Resource, silver.ResolvedHeapEntry], 0)
	for _, bhe := range basicHeap.RawHeapEntries().ToSeq() {
		het := bhe.Het()
		if het == silver.FieldType || het == silver.QPFieldType {
			for _, kv := range program.FieldsByName().Entries() {
				fn, fv := kv.F1, kv.F2
				if fn == bhe.Field()[0] {
					foundColl := false
					for _, coll := range collections {
						if coll.Id() == bhe.ValueID() {
							ans = rt.Prepend(rt.T2[silver.Resource, silver.ResolvedHeapEntry](fv,
								silver.NewFieldResolvedEntry(bhe.Reference()[0], bhe.Field()[0], coll.Value(), bhe.Perm(), fv.Typ(), bhe.Het())), ans)
							foundColl = true
							break
						}
					}
					if !foundColl {
						ans = rt.Prepend(rt.T2[silver.Resource, silver.ResolvedHeapEntry](fv,
							silver.NewFieldResolvedEntry(bhe.Reference()[0], bhe.Field()[0],
								silver.CounterexampleValue.Literal(bhe.ValueID(), rt.Some[silver.Type](fv.Typ())), bhe.Perm(), fv.Typ(), bhe.Het())), ans)
					}
				}
			}
		} else if het == silver.PredicateType || het == silver.QPPredicateType {
			for _, kv := range program.PredicatesByName().Entries() {
				pn, pv := kv.F1, kv.F2
				if pn == bhe.Reference()[0] {
					argExps := make([]silver.Exp, 0)
					formalArgs := pv.FormalArgs()
					for i, v := range bhe.Field() {
						if i < len(formalArgs) {
							argExps = append(argExps, silver.CounterexampleValue.Literal(v, rt.Some(formalArgs[i].Typ())))
						}
					}
					var translatedArgs rt.Option[rt.Map[silver.Exp, silver.ModelEntry]] = bhe.InsidePredicate()
					if ip, ok := bhe.InsidePredicate().Unpack(); ok {
						mapped := rt.EmptyMap[silver.Exp, silver.ModelEntry]()
						for _, kve := range ip.Entries() {
							name := translNames.GetOrElse(rt.Str(kve.F2), func() string {
								return rt.Str(model.Entries().GetOrElse(rt.Str(kve.F2), func() silver.ModelEntry { return kve.F2 }))
							})
							mapped = mapped.Updated(kve.F1, silver.ModelEntry(silver.NewConstantEntry(name)))
						}
						translatedArgs = rt.Some(mapped)
					}
					ans = rt.Prepend(rt.T2[silver.Resource, silver.ResolvedHeapEntry](pv,
						silver.NewPredResolvedEntry(bhe.Reference()[0], argExps, bhe.Perm(), translatedArgs, bhe.Het())), ans)
				}
			}
		} else if het == silver.MagicWandType || het == silver.QPMagicWandType {
			argValues := make([]string, 0, len(bhe.Field()))
			for _, x := range bhe.Field() {
				argValues = append(argValues, translNames.GetOrElse(x, func() string { return x }))
			}
			for idx, mw := range program.MagicWandStructures() {
				wandName := "wand@" + strconv.Itoa(idx)
				if bhe.Reference()[0] == wandName {
					ans = rt.Prepend(rt.T2[silver.Resource, silver.ResolvedHeapEntry](mw,
						silver.WandResolvedEntryObj.FromStructure(mw, argValues, bhe.Perm(), bhe.Het(), program)), ans)
				}
			}
		} else {
			fmt.Println("This type of heap entry could not be matched correctly!")
		}
	}
	return silver.NewHeapCounterexample(ans)
}

func (o *SiliconResolvedCounterexampleObjT) DetTranslatedDomains(domEntries []*silver.BasicDomainEntry,
	namesMap rt.Map[string, string]) []*silver.BasicDomainEntry {
	out := make([]*silver.BasicDomainEntry, 0, len(domEntries))
	for _, de := range domEntries {
		out = append(out, silver.NewBasicDomainEntry(de.Name(), de.Types(), o.DetTranslatedFunctions(de.Functions(), namesMap)))
	}
	return out
}

func (o *SiliconResolvedCounterexampleObjT) DetTranslatedFunctions(funEntries []*silver.BasicFunctionEntry,
	namesMap rt.Map[string, string]) []*silver.BasicFunctionEntry {
	out := make([]*silver.BasicFunctionEntry, 0, len(funEntries))
	for _, bf := range funEntries {
		out = append(out, o.DetNameTranslationOfFunction(bf, namesMap))
	}
	return out
}

func (o *SiliconResolvedCounterexampleObjT) DetNameTranslationOfFunction(fun *silver.BasicFunctionEntry,
	namesMap rt.Map[string, string]) *silver.BasicFunctionEntry {
	translatedFun := rt.EmptyMap[[]string, string]()
	for _, kv := range fun.Options().Entries() {
		in := make([]string, 0, len(kv.F1))
		for _, intName := range kv.F1 {
			in = append(in, namesMap.GetOrElse(intName, func() string { return intName }))
		}
		translatedFun = translatedFun.Updated(in, namesMap.GetOrElse(kv.F2, func() string { return kv.F2 }))
	}
	translatedEls := namesMap.GetOrElse(fun.Default(), func() string { return fun.Default() })
	return silver.NewBasicFunctionEntry(fun.Fname(), fun.Argtypes(), fun.ReturnType(), translatedFun, translatedEls)
}
