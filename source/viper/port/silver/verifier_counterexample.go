// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/verifier/Counterexample.scala

package silver

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
)

// Classes used to build general counterexamples. Two layers are distinguished:
//
//   - a "raw" counterexample (RawCounterexample) that collects the information from the backend
//     model in a simple form, with heap resources still identified by the backend-internal
//     (SMT/Boogie) reference and field identifiers, and
//   - a "resolved" counterexample (ResolvedCounterexample) that makes the raw one
//     human-readable, e.g. by binding heap resources to their AST nodes (fields, predicates and
//     magic wands).
//
// Legacy counterexample formats are defined elsewhere: Silicon-specific mapped counterexample inside Silicon,
// and the old variable-only counterexample is defined along with Viper's format for SMT model entries
// in viper.silver.verifier.VerificationError.
//
// Values are represented as ordinary Viper AST expressions (Exp). Literals that have no
// ordinary Viper representation use the dedicated counterexample literals RefLit (a
// concrete reference) and BackendValueLit (an otherwise opaque backend value).

// RawCounterexample is the raw counterexample trait.
type RawCounterexample interface {
	Is_RawCounterexample()
	BasicVariables() []*CEVariable
	AllSequences() []*CECollection
	AllSets() []*CECollection
	AllMultisets() []*CECollection
	AllMaps() []*CECollection
	// AllCollections is the lazy val allCollections.
	AllCollections() []*CECollection
	AllRawHeaps() []rt.Tuple2[string, *RawHeap]

	DomainEntries() []*BasicDomainEntry
	NonDomainFunctions() []*BasicFunctionEntry
}

// RawCounterexampleBase holds the lazy val of trait RawCounterexample.
type RawCounterexampleBase struct {
	rt.SelfHolder
	allCollections rt.Lazy[[]*CECollection]
}

// InitRawCounterexampleBase initialises the trait base with its self reference.
func (b *RawCounterexampleBase) InitRawCounterexampleBase(self RawCounterexample) {
	b.InitSelf(self)
}

func (*RawCounterexampleBase) Is_RawCounterexample() {}

// AllCollections is the lazy val allCollections = allSequences ++ allSets ++ allMultisets ++ allMaps.
func (b *RawCounterexampleBase) AllCollections() []*CECollection {
	return b.allCollections.Get(func() []*CECollection {
		s := b.Self().(RawCounterexample)
		out := append([]*CECollection{}, s.AllSequences()...)
		out = append(out, s.AllSets()...)
		out = append(out, s.AllMultisets()...)
		out = append(out, s.AllMaps()...)
		return out
	})
}

// ResolvedCounterexample is the resolved counterexample trait.
type ResolvedCounterexample interface {
	Is_ResolvedCounterexample()
	RawCE() RawCounterexample
	CeStore() *StoreCounterexample
	CeHeaps() []rt.Tuple2[string, *HeapCounterexample]
	DomainEntries() []*BasicDomainEntry
	FunctionEntries() []*BasicFunctionEntry
	// HeapMap is the lazy val heapMap = ceHeaps.toMap.
	HeapMap() rt.Map[string, *HeapCounterexample]
	// DomainsAndFunctions is the lazy val domainsAndFunctions = domainEntries ++ functionEntries.
	DomainsAndFunctions() []any
}

// ResolvedCounterexampleBase holds the lazy vals of trait ResolvedCounterexample.
type ResolvedCounterexampleBase struct {
	rt.SelfHolder
	heapMap             rt.Lazy[rt.Map[string, *HeapCounterexample]]
	domainsAndFunctions rt.Lazy[[]any]
}

// InitResolvedCounterexampleBase initialises the trait base with its self reference.
func (b *ResolvedCounterexampleBase) InitResolvedCounterexampleBase(self ResolvedCounterexample) {
	b.InitSelf(self)
}

func (*ResolvedCounterexampleBase) Is_ResolvedCounterexample() {}

// HeapMap is the lazy val heapMap = ceHeaps.toMap.
func (b *ResolvedCounterexampleBase) HeapMap() rt.Map[string, *HeapCounterexample] {
	return b.heapMap.Get(func() rt.Map[string, *HeapCounterexample] {
		s := b.Self().(ResolvedCounterexample)
		return rt.MapOf(s.CeHeaps()...)
	})
}

// DomainsAndFunctions is the lazy val domainsAndFunctions = domainEntries ++ functionEntries.
// The Scala element type is the common supertype of BasicDomainEntry and BasicFunctionEntry, rendered as any.
func (b *ResolvedCounterexampleBase) DomainsAndFunctions() []any {
	return b.domainsAndFunctions.Get(func() []any {
		s := b.Self().(ResolvedCounterexample)
		return rt.Concat(rt.Up[any](s.DomainEntries()), rt.Up[any](s.FunctionEntries()))
	})
}

// CounterexampleValueT is the object CounterexampleValue: helper for turning a backend value string
// (plus an optional Viper type) into the AST expression that represents it in a counterexample.
type CounterexampleValueT struct{ _ byte }

var CounterexampleValue = &CounterexampleValueT{}

// counterexampleValueSmtNegative is the private val smtNegative: SMT solvers represent negative integers as an application, e.g. "(- 1)".
var counterexampleValueSmtNegative = regexp.MustCompile(`^\([\s\v]*-[\s\v]*(\d+)[\s\v]*\)$`)

// counterexampleValueSmtRealDiv is the private val smtRealDiv: SMT solvers represent a rational as a division application, e.g. "(/ 1.0 2.0)".
var counterexampleValueSmtRealDiv = regexp.MustCompile(`^\([\s\v]*/[\s\v]+([^\s\v]+)[\s\v]+([^\s\v]+)[\s\v]*\)$`)

// ParseInt parses an integer from its backend string representation, handling SMT-style negatives.
func (*CounterexampleValueT) ParseInt(value string) rt.Option[*big.Int] {
	trimmed := rt.JavaTrim(value)
	if v, ok := new(big.Int).SetString(trimmed, 10); ok {
		return rt.Some(v)
	}
	if m := counterexampleValueSmtNegative.FindStringSubmatch(trimmed); m != nil {
		digits, _ := new(big.Int).SetString(m[1], 10)
		return rt.Some(new(big.Int).Neg(digits))
	}
	return rt.None[*big.Int]()
}

// ParseBool parses a boolean from its backend string representation.
func (*CounterexampleValueT) ParseBool(value string) rt.Option[bool] {
	switch strings.ToLower(rt.JavaTrim(value)) {
	case "true":
		return rt.Some(true)
	case "false":
		return rt.Some(false)
	default:
		return rt.None[bool]()
	}
}

// parseRationalToken parses a single rational token — an integer "3", a fraction "1/2" or a decimal "0.5"/"1.0" —
// into a (numerator, denominator) pair.
func (c *CounterexampleValueT) parseRationalToken(value string) rt.Option[rt.Tuple2[*big.Int, *big.Int]] {
	parts := rt.JavaSplit(rt.JavaTrim(value), "/")
	switch {
	case len(parts) == 2:
		ni := c.ParseInt(parts[0])
		di := c.ParseInt(parts[1])
		if ni.IsDefined() && di.IsDefined() && di.Get().Sign() != 0 {
			return rt.Some(rt.T2(ni.Get(), di.Get()))
		}
		return rt.None[rt.Tuple2[*big.Int, *big.Int]]()
	case len(parts) == 1 && strings.Contains(parts[0], "."):
		single := parts[0]
		dotParts := strings.SplitN(single, ".", 2)
		intPart := dotParts[0]
		fracPart := ""
		if len(dotParts) > 1 {
			fracPart = dotParts[1]
		}
		digits := intPart + fracPart
		if digits == "" {
			digits = "0"
		}
		num := c.ParseInt(digits)
		if !num.IsDefined() {
			return rt.None[rt.Tuple2[*big.Int, *big.Int]]()
		}
		den := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(len(fracPart))), nil)
		return rt.Some(rt.T2(num.Get(), den))
	case len(parts) == 1:
		i := c.ParseInt(parts[0])
		if !i.IsDefined() {
			return rt.None[rt.Tuple2[*big.Int, *big.Int]]()
		}
		return rt.Some(rt.T2(i.Get(), big.NewInt(1)))
	default:
		return rt.None[rt.Tuple2[*big.Int, *big.Int]]()
	}
}

// ParsePerm parses a permission amount from its backend representation — a fraction "1/2", an SMT real
// division "(/ 1.0 2.0)", a decimal or an integer — into a reduced "numerator/denominator"
// permission literal (rendered like the permission amounts elsewhere in the counterexample, e.g.
// "1/2", rather than as an AST fraction "1 / 2").
func (c *CounterexampleValueT) ParsePerm(value string) rt.Option[Exp] {
	var fraction rt.Option[rt.Tuple2[*big.Int, *big.Int]]
	trimmed := rt.JavaTrim(value)
	if m := counterexampleValueSmtRealDiv.FindStringSubmatch(trimmed); m != nil {
		a := c.parseRationalToken(m[1])
		b := c.parseRationalToken(m[2])
		fraction = rt.None[rt.Tuple2[*big.Int, *big.Int]]()
		if a.IsDefined() && b.IsDefined() && b.Get().F1.Sign() != 0 {
			an, ad := a.Get().F1, a.Get().F2
			bn, bd := b.Get().F1, b.Get().F2
			fraction = rt.Some(rt.T2(new(big.Int).Mul(an, bd), new(big.Int).Mul(ad, bn)))
		}
	} else {
		fraction = c.parseRationalToken(trimmed)
	}
	if !fraction.IsDefined() {
		return rt.None[Exp]()
	}
	n, d := fraction.Get().F1, fraction.Get().F2
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(n), new(big.Int).Abs(d))
	if g.Cmp(big.NewInt(1)) < 0 {
		g = big.NewInt(1)
	}
	return rt.Some(Exp(NewBackendValueLit(
		fmt.Sprintf("%s/%s", new(big.Int).Quo(n, g).String(), new(big.Int).Quo(d, g).String()),
		Perm, NoPosition, NoInfo, NoTrafos)))
}

// InferLiteral infers a literal from a backend value string when no Viper type is available. The element
// types of collections are not always known, so this makes value comparison robust: an integer
// or boolean value becomes the corresponding literal regardless of whether the type was inferred.
func (c *CounterexampleValueT) InferLiteral(value string) Exp {
	if i := c.ParseInt(value); i.IsDefined() {
		return Exp(NewIntLit(i.Get(), NoPosition, NoInfo, NoTrafos))
	}
	if b := c.ParseBool(value); b.IsDefined() {
		return Exp(BoolLitObj.Apply(b.Get(), NoPosition, NoInfo, NoTrafos))
	}
	return Exp(NewBackendValueLit(value, InternalTypeObj, NoPosition, NoInfo, NoTrafos))
}

// Literal turns a backend value string and an optional Viper type into a counterexample literal.
func (c *CounterexampleValueT) Literal(value string, typ rt.Option[Type]) Exp {
	t, ok := typ.Unpack()
	if !ok {
		return c.InferLiteral(value)
	}
	switch {
	case rt.Equal(t, Int):
		if i := c.ParseInt(value); i.IsDefined() {
			return Exp(NewIntLit(i.Get(), NoPosition, NoInfo, NoTrafos))
		}
		return Exp(NewBackendValueLit(value, Int, NoPosition, NoInfo, NoTrafos))
	case rt.Equal(t, Bool):
		if b := c.ParseBool(value); b.IsDefined() {
			return Exp(BoolLitObj.Apply(b.Get(), NoPosition, NoInfo, NoTrafos))
		}
		return Exp(NewBackendValueLit(value, Bool, NoPosition, NoInfo, NoTrafos))
	case rt.Equal(t, Ref):
		return Exp(NewRefLit(value, NoPosition, NoInfo, NoTrafos))
	case rt.Equal(t, Perm):
		if p := c.ParsePerm(value); p.IsDefined() {
			return p.Get()
		}
		return Exp(NewBackendValueLit(value, Perm, NoPosition, NoInfo, NoTrafos))
	default:
		return Exp(NewBackendValueLit(value, t, NoPosition, NoInfo, NoTrafos))
	}
}

// StoreCounterexample is the store (local variables) of a resolved counterexample.
type StoreCounterexample struct {
	storeEntries []*StoreEntry
	str          rt.Lazy[string]
	asMap        rt.Lazy[rt.Map[string, Exp]]
}

func NewStoreCounterexample(storeEntries []*StoreEntry) *StoreCounterexample {
	return &StoreCounterexample{storeEntries: storeEntries}
}

func (s *StoreCounterexample) StoreEntries() []*StoreEntry { return s.storeEntries }

func (s *StoreCounterexample) String() string {
	return s.str.Get(func() string {
		parts := make([]string, 0, len(s.storeEntries))
		for _, x := range s.storeEntries {
			parts = append(parts, x.String())
		}
		return counterexampleMkString(parts, "", "\n", "\n")
	})
}

// AsMap is the lazy val asMap: Map[String, ast.Exp].
func (s *StoreCounterexample) AsMap() rt.Map[string, Exp] {
	return s.asMap.Get(func() rt.Map[string, Exp] {
		pairs := make([]rt.Tuple2[string, Exp], 0, len(s.storeEntries))
		for _, se := range s.storeEntries {
			pairs = append(pairs, rt.T2(se.Id().Name(), se.Entry()))
		}
		return rt.MapOf(pairs...)
	})
}

func (*StoreCounterexample) ProductPrefix() string { return "StoreCounterexample" }
func (s *StoreCounterexample) ProductElements() []any {
	return []any{s.storeEntries}
}

// StoreEntry is a local (store) variable together with its value.
type StoreEntry struct {
	id    AbstractLocalVar
	entry Exp
	str   rt.Lazy[string]
}

func NewStoreEntry(id AbstractLocalVar, entry Exp) *StoreEntry {
	return &StoreEntry{id: id, entry: entry}
}

func (s *StoreEntry) Id() AbstractLocalVar { return s.id }
func (s *StoreEntry) Entry() Exp           { return s.entry }

func (s *StoreEntry) String() string {
	return s.str.Get(func() string {
		return fmt.Sprintf("Variable Name: %s, Value: %s, Type: %s", s.id.Name(), s.entry.String(), rt.Str(s.id.Typ()))
	})
}
func (*StoreEntry) ProductPrefix() string { return "StoreEntry" }
func (s *StoreEntry) ProductElements() []any {
	return []any{s.id, s.entry}
}

// HeapCounterexample is the resolved heap of a counterexample.
type HeapCounterexample struct {
	heapEntries []rt.Tuple2[Resource, ResolvedHeapEntry]
	finalString string
	containsQP  bool
	str         rt.Lazy[string]
}

func NewHeapCounterexample(heapEntries []rt.Tuple2[Resource, ResolvedHeapEntry]) *HeapCounterexample {
	h := &HeapCounterexample{heapEntries: heapEntries}
	h.finalString = ""
	h.containsQP = false
	for _, p := range heapEntries {
		he := p.F2
		if he.EntryType() == QPFieldType || he.EntryType() == QPPredicateType || he.EntryType() == QPMagicWandType {
			h.containsQP = true
		}
	}
	if h.containsQP {
		h.finalString += "The heap contains quantified permissions. Thus, we might own some permissions which are not shown in the counterexample.\n"
	}
	for _, se := range heapEntries {
		h.finalString += se.F2.String() + "\n"
	}
	return h
}

// FinalString is the var finalString.
func (h *HeapCounterexample) FinalString() string { return h.finalString }

// SetFinalString is the setter of the var finalString.
func (h *HeapCounterexample) SetFinalString(v string) { h.finalString = v }

// ContainsQP is the var containsQP.
func (h *HeapCounterexample) ContainsQP() bool { return h.containsQP }

// SetContainsQP is the setter of the var containsQP.
func (h *HeapCounterexample) SetContainsQP(v bool) { h.containsQP = v }

func (h *HeapCounterexample) HeapEntries() []rt.Tuple2[Resource, ResolvedHeapEntry] {
	return h.heapEntries
}

func (h *HeapCounterexample) String() string {
	return h.str.Get(func() string { return h.finalString })
}
func (*HeapCounterexample) ProductPrefix() string { return "HeapCounterexample" }
func (h *HeapCounterexample) ProductElements() []any {
	return []any{h.heapEntries}
}

// ResolvedHeapEntry is a resolved heap entry.
type ResolvedHeapEntry interface {
	Is_ResolvedHeapEntry()
	// EntryType is the val entryType of the trait.
	EntryType() HeapEntryType
	String() string
}

// FieldResolvedEntry is a resolved field heap entry.
type FieldResolvedEntry struct {
	ref   string
	field string
	entry Exp
	perm  rt.Option[*Rational]
	typ   Type
	het   HeapEntryType
	str   rt.Lazy[string]
}

func NewFieldResolvedEntry(ref string, field string, entry Exp, perm rt.Option[*Rational], typ Type, het HeapEntryType) *FieldResolvedEntry {
	return &FieldResolvedEntry{ref: ref, field: field, entry: entry, perm: perm, typ: typ, het: het}
}

func (*FieldResolvedEntry) Is_ResolvedHeapEntry()        {}
func (e *FieldResolvedEntry) EntryType() HeapEntryType   { return e.het }
func (e *FieldResolvedEntry) Ref() string                { return e.ref }
func (e *FieldResolvedEntry) Field() string              { return e.field }
func (e *FieldResolvedEntry) Entry() Exp                 { return e.entry }
func (e *FieldResolvedEntry) Perm() rt.Option[*Rational] { return e.perm }
func (e *FieldResolvedEntry) Typ() Type                  { return e.typ }
func (e *FieldResolvedEntry) Het() HeapEntryType         { return e.het }

func (e *FieldResolvedEntry) String() string {
	return e.str.Get(func() string {
		return fmt.Sprintf("Field Entry: %s.%s --> (Value: %s, Type: %s, Perm: %s)",
			e.ref, e.field, e.entry.String(), rt.Str(e.typ), counterexamplePermString(e.perm))
	})
}
func (*FieldResolvedEntry) ProductPrefix() string { return "FieldResolvedEntry" }
func (e *FieldResolvedEntry) ProductElements() []any {
	return []any{e.ref, e.field, e.entry, e.perm, e.typ, e.het}
}

// PredResolvedEntry is a resolved predicate heap entry.
type PredResolvedEntry struct {
	name            string
	args            []Exp
	perm            rt.Option[*Rational]
	insidePredicate rt.Option[rt.Map[Exp, ModelEntry]]
	het             HeapEntryType
	str             rt.Lazy[string]
}

func NewPredResolvedEntry(name string, args []Exp, perm rt.Option[*Rational], insidePredicate rt.Option[rt.Map[Exp, ModelEntry]], het HeapEntryType) *PredResolvedEntry {
	return &PredResolvedEntry{name: name, args: args, perm: perm, insidePredicate: insidePredicate, het: het}
}

func (*PredResolvedEntry) Is_ResolvedHeapEntry()        {}
func (e *PredResolvedEntry) EntryType() HeapEntryType   { return e.het }
func (e *PredResolvedEntry) Name() string               { return e.name }
func (e *PredResolvedEntry) Args() []Exp                { return e.args }
func (e *PredResolvedEntry) Perm() rt.Option[*Rational] { return e.perm }
func (e *PredResolvedEntry) InsidePredicate() rt.Option[rt.Map[Exp, ModelEntry]] {
	return e.insidePredicate
}
func (e *PredResolvedEntry) Het() HeapEntryType { return e.het }

func (e *PredResolvedEntry) String() string {
	return e.str.Get(func() string {
		argStrs := make([]string, 0, len(e.args))
		for _, a := range e.args {
			argStrs = append(argStrs, a.String())
		}
		return fmt.Sprintf("Predicate Entry: %s(%s --> (Perm: %s) %s",
			e.name, counterexampleMkString(argStrs, "", ", ", ")"),
			counterexamplePermString(e.perm),
			counterexampleInsidePredString(e.insidePredicate))
	})
}
func (*PredResolvedEntry) ProductPrefix() string { return "PredResolvedEntry" }
func (e *PredResolvedEntry) ProductElements() []any {
	return []any{e.name, e.args, e.perm, e.insidePredicate, e.het}
}

// WandResolvedEntry is a resolved magic-wand heap entry.
type WandResolvedEntry struct {
	left  Exp
	right Exp
	perm  rt.Option[*Rational]
	het   HeapEntryType
	str   rt.Lazy[string]
}

func NewWandResolvedEntry(left Exp, right Exp, perm rt.Option[*Rational], het HeapEntryType) *WandResolvedEntry {
	return &WandResolvedEntry{left: left, right: right, perm: perm, het: het}
}

func (*WandResolvedEntry) Is_ResolvedHeapEntry()        {}
func (e *WandResolvedEntry) EntryType() HeapEntryType   { return e.het }
func (e *WandResolvedEntry) Left() Exp                  { return e.left }
func (e *WandResolvedEntry) Right() Exp                 { return e.right }
func (e *WandResolvedEntry) Perm() rt.Option[*Rational] { return e.perm }
func (e *WandResolvedEntry) Het() HeapEntryType         { return e.het }

func (e *WandResolvedEntry) String() string {
	return e.str.Get(func() string {
		mw := NewMagicWand(e.left, e.right, NoPosition, NoInfo, NoTrafos)
		return fmt.Sprintf("Magic Wand Entry: %s (Perm: %s)", mw.String(), counterexamplePermString(e.perm))
	})
}
func (*WandResolvedEntry) ProductPrefix() string { return "WandResolvedEntry" }
func (e *WandResolvedEntry) ProductElements() []any {
	return []any{e.left, e.right, e.perm, e.het}
}

// WandResolvedEntryObjT is the companion object of WandResolvedEntry.
type WandResolvedEntryObjT struct{ _ byte }

var WandResolvedEntryObj = &WandResolvedEntryObjT{}

// FromStructure builds a wand entry for the magic-wand structure `mw`, substituting the instance's argument
// values (`argValues`, given in the order of `subexpressionsToEvaluate`) into the wand's two
// sides. The substituted values are the same counterexample literals used elsewhere in the model.
func (*WandResolvedEntryObjT) FromStructure(mw *MagicWand, argValues []string,
	perm rt.Option[*Rational], het HeapEntryType, program *Program) *WandResolvedEntry {
	structure := mw.Structure(program, true)
	holes := structure.SubexpressionsToEvaluate(program)
	var argExps []Exp
	for i := 0; i < len(holes) && i < len(argValues); i++ {
		hole := holes[i]
		argExps = append(argExps, CounterexampleValue.Literal(argValues[i], rt.Some(hole.Typ())))
	}
	var pairs []rt.Tuple2[Node, Node]
	for i := 0; i < len(holes) && i < len(argExps); i++ {
		pairs = append(pairs, rt.T2(Node(holes[i]), Node(argExps[i])))
	}
	repl := rt.MapOf(pairs...)
	transformed := rt.As[*MagicWand](Node_Replace2(structure, repl))
	return NewWandResolvedEntry(transformed.Left(), transformed.Right(), perm, het)
}

// CEVariable is a local (store) variable together with its value.
// value is an AST expression (a literal such as IntLit/RefLit, or a collection
// expression such as ExplicitSeq).
type CEVariable struct {
	name  string
	value Exp
	typ   rt.Option[Type]
	str   rt.Lazy[string]
}

func NewCEVariable(name string, value Exp, typ rt.Option[Type]) *CEVariable {
	return &CEVariable{name: name, value: value, typ: typ}
}

func (v *CEVariable) Name() string         { return v.name }
func (v *CEVariable) Value() Exp           { return v.value }
func (v *CEVariable) Typ() rt.Option[Type] { return v.typ }

func (v *CEVariable) String() string {
	return v.str.Get(func() string {
		typStr := "None"
		if t, ok := v.typ.Unpack(); ok {
			typStr = rt.Str(t)
		}
		return fmt.Sprintf("Variable Name: %s, Value: %s, Type: %s", v.name, v.value.String(), typStr)
	})
}
func (*CEVariable) ProductPrefix() string { return "CEVariable" }
func (v *CEVariable) ProductElements() []any {
	return []any{v.name, v.value, v.typ}
}

// CECollection is a collection value (sequence, set or multiset) reconstructed from the model, together with its
// backend-internal identifier id. value is the corresponding AST collection expression
// (e.g. ExplicitSeq); id is used to link store variables and heap values to the
// collection they refer to.
type CECollection struct {
	id    string
	value Exp
	str   rt.Lazy[string]
}

func NewCECollection(id string, value Exp) *CECollection {
	return &CECollection{id: id, value: value}
}

func (c *CECollection) Id() string { return c.id }
func (c *CECollection) Value() Exp { return c.value }

func (c *CECollection) String() string {
	return c.str.Get(func() string {
		return fmt.Sprintf("%s = %s", c.id, c.value.String())
	})
}
func (*CECollection) ProductPrefix() string { return "CECollection" }
func (c *CECollection) ProductElements() []any {
	return []any{c.id, c.value}
}

// RawHeap is the raw heap of a counterexample.
type RawHeap struct {
	rawHeapEntries rt.Set[*RawHeapEntry]
	str            rt.Lazy[string]
}

func NewRawHeap(rawHeapEntries rt.Set[*RawHeapEntry]) *RawHeap {
	return &RawHeap{rawHeapEntries: rawHeapEntries}
}

func (h *RawHeap) RawHeapEntries() rt.Set[*RawHeapEntry] { return h.rawHeapEntries }

func (h *RawHeap) String() string {
	return h.str.Get(func() string {
		seq := h.rawHeapEntries.ToSeq()
		parts := make([]string, 0, len(seq))
		for _, x := range seq {
			parts = append(parts, x.String())
		}
		// rawHeapEntries is a Set, so mapping it to strings drops equal renderings.
		return counterexampleMkString(rt.SetOf(parts...).ToSeq(), "", "\n", "")
	})
}
func (*RawHeap) ProductPrefix() string { return "RawHeap" }
func (h *RawHeap) ProductElements() []any {
	return []any{h.rawHeapEntries}
}

// RawHeapEntry is one raw heap entry of a counterexample.
type RawHeapEntry struct {
	reference       []string
	field           []string
	valueID         string
	perm            rt.Option[*Rational]
	het             HeapEntryType
	insidePredicate rt.Option[rt.Map[Exp, ModelEntry]]
	str             rt.Lazy[string]
}

func NewRawHeapEntry(reference []string, field []string, valueID string, perm rt.Option[*Rational], het HeapEntryType, insidePredicate rt.Option[rt.Map[Exp, ModelEntry]]) *RawHeapEntry {
	return &RawHeapEntry{reference: reference, field: field, valueID: valueID, perm: perm, het: het, insidePredicate: insidePredicate}
}

func (e *RawHeapEntry) Reference() []string        { return e.reference }
func (e *RawHeapEntry) Field() []string            { return e.field }
func (e *RawHeapEntry) ValueID() string            { return e.valueID }
func (e *RawHeapEntry) Perm() rt.Option[*Rational] { return e.perm }
func (e *RawHeapEntry) Het() HeapEntryType         { return e.het }
func (e *RawHeapEntry) InsidePredicate() rt.Option[rt.Map[Exp, ModelEntry]] {
	return e.insidePredicate
}

func (e *RawHeapEntry) String() string {
	return e.str.Get(func() string {
		permission := "None"
		if p, ok := e.perm.Unpack(); ok {
			permission = p.String()
		}
		ref := "(" + strings.Join(e.reference, ", ") + ")"
		fld := "(" + strings.Join(e.field, ", ") + ")"
		if e.het == PredicateType {
			inside := ""
			if m, ok := e.insidePredicate.Unpack(); ok && m.NonEmpty() {
				inside = counterexampleInsidePredBody(m)
			}
			return fmt.Sprintf("Heap entry: %s + %s --> (Permission: %s) %s", ref, fld, permission, inside)
		}
		return fmt.Sprintf("Heap entry: %s + %s --> (Value: %s, Permission: %s)", ref, fld, e.valueID, permission)
	})
}
func (*RawHeapEntry) ProductPrefix() string { return "RawHeapEntry" }
func (e *RawHeapEntry) ProductElements() []any {
	return []any{e.reference, e.field, e.valueID, e.perm, e.het, e.insidePredicate}
}

// BasicDomainEntry is a domain entry of a counterexample.
type BasicDomainEntry struct {
	name      string
	types     []Type
	functions []*BasicFunctionEntry
	valueName string
	str       rt.Lazy[string]
}

func NewBasicDomainEntry(name string, types []Type, functions []*BasicFunctionEntry) *BasicDomainEntry {
	d := &BasicDomainEntry{name: name, types: types, functions: functions}
	d.valueName = name + d.printTypes()
	return d
}

func (d *BasicDomainEntry) Name() string                     { return d.name }
func (d *BasicDomainEntry) Types() []Type                    { return d.types }
func (d *BasicDomainEntry) Functions() []*BasicFunctionEntry { return d.functions }
func (d *BasicDomainEntry) ValueName() string                { return d.valueName }

func (d *BasicDomainEntry) String() string {
	return d.str.Get(func() string {
		parts := make([]string, 0, len(d.functions))
		for _, f := range d.functions {
			parts = append(parts, f.String())
		}
		return fmt.Sprintf("domain %s{\n %s\n}", d.valueName, strings.Join(parts, "\n"))
	})
}

// printTypes is the private def printTypes.
func (d *BasicDomainEntry) printTypes() string {
	if len(d.types) == 0 {
		return ""
	}
	parts := make([]string, 0, len(d.types))
	for _, t := range d.types {
		parts = append(parts, d.printType(t))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// printType is the private def printType.
func (d *BasicDomainEntry) printType(t Type) string {
	if tv, ok := t.(*TypeVar); ok {
		return tv.Name()
	}
	return rt.Str(t)
}

func (*BasicDomainEntry) ProductPrefix() string { return "BasicDomainEntry" }
func (d *BasicDomainEntry) ProductElements() []any {
	return []any{d.name, d.types, d.functions}
}

// BasicFunctionEntry is a function entry of a counterexample.
type BasicFunctionEntry struct {
	fname      string
	argtypes   []Type
	returnType Type
	options    rt.Map[[]string, string]
	def        string
	str        rt.Lazy[string]
}

func NewBasicFunctionEntry(fname string, argtypes []Type, returnType Type, options rt.Map[[]string, string], def string) *BasicFunctionEntry {
	return &BasicFunctionEntry{fname: fname, argtypes: argtypes, returnType: returnType, options: options, def: def}
}

func (f *BasicFunctionEntry) Fname() string                     { return f.fname }
func (f *BasicFunctionEntry) Argtypes() []Type                  { return f.argtypes }
func (f *BasicFunctionEntry) ReturnType() Type                  { return f.returnType }
func (f *BasicFunctionEntry) Options() rt.Map[[]string, string] { return f.options }
func (f *BasicFunctionEntry) Default() string                   { return f.def }

func (f *BasicFunctionEntry) String() string {
	return f.str.Get(func() string {
		if f.options.NonEmpty() {
			parts := make([]string, 0)
			for _, o := range f.options.Entries() {
				parts = append(parts, "    "+strings.Join(o.F1, " ")+" -> "+o.F2)
			}
			argParts := make([]string, 0, len(f.argtypes))
			for _, a := range f.argtypes {
				argParts = append(argParts, rt.Str(a))
			}
			return f.fname + "(" + strings.Join(argParts, ",") + "):" + rt.Str(f.returnType) + "{\n" +
				strings.Join(parts, "\n") + "\n    else -> " + f.def + "\n}"
		}
		return f.fname + "{\n    " + f.def + "\n}"
	})
}
func (*BasicFunctionEntry) ProductPrefix() string { return "BasicFunctionEntry" }
func (f *BasicFunctionEntry) ProductElements() []any {
	return []any{f.fname, f.argtypes, f.returnType, f.options, f.def}
}

// HeapEntryType is the sealed trait of heap entry types.
type HeapEntryType interface {
	Is_HeapEntryType()
}

// FieldTypeT is the case object FieldType.
type FieldTypeT struct{ _ byte }

var FieldType = &FieldTypeT{}

func (*FieldTypeT) Is_HeapEntryType()      {}
func (*FieldTypeT) ProductPrefix() string  { return "FieldType" }
func (*FieldTypeT) ProductElements() []any { return nil }

// PredicateTypeT is the case object PredicateType.
type PredicateTypeT struct{ _ byte }

var PredicateType = &PredicateTypeT{}

func (*PredicateTypeT) Is_HeapEntryType()      {}
func (*PredicateTypeT) ProductPrefix() string  { return "PredicateType" }
func (*PredicateTypeT) ProductElements() []any { return nil }

// QPFieldTypeT is the case object QPFieldType.
type QPFieldTypeT struct{ _ byte }

var QPFieldType = &QPFieldTypeT{}

func (*QPFieldTypeT) Is_HeapEntryType()      {}
func (*QPFieldTypeT) ProductPrefix() string  { return "QPFieldType" }
func (*QPFieldTypeT) ProductElements() []any { return nil }

// QPPredicateTypeT is the case object QPPredicateType.
type QPPredicateTypeT struct{ _ byte }

var QPPredicateType = &QPPredicateTypeT{}

func (*QPPredicateTypeT) Is_HeapEntryType()      {}
func (*QPPredicateTypeT) ProductPrefix() string  { return "QPPredicateType" }
func (*QPPredicateTypeT) ProductElements() []any { return nil }

// MagicWandTypeT is the case object MagicWandType.
type MagicWandTypeT struct{ _ byte }

var MagicWandType = &MagicWandTypeT{}

func (*MagicWandTypeT) Is_HeapEntryType()      {}
func (*MagicWandTypeT) ProductPrefix() string  { return "MagicWandType" }
func (*MagicWandTypeT) ProductElements() []any { return nil }

// QPMagicWandTypeT is the case object QPMagicWandType.
type QPMagicWandTypeT struct{ _ byte }

var QPMagicWandType = &QPMagicWandTypeT{}

func (*QPMagicWandTypeT) Is_HeapEntryType()      {}
func (*QPMagicWandTypeT) ProductPrefix() string  { return "QPMagicWandType" }
func (*QPMagicWandTypeT) ProductElements() []any { return nil }

// Rational is the helper class for permissions.
type Rational struct {
	n           *big.Int
	d           *big.Int
	g           *big.Int
	numerator   *big.Int
	denominator *big.Int
	str         rt.Lazy[string]
}

// NewRational checks the requirement d != 0 and normalises the fraction by the gcd.
func NewRational(n *big.Int, d *big.Int) *Rational {
	rt.Require(d.Sign() != 0, func() string { return "Denominator of Rational must not be 0." })
	r := &Rational{n: n, d: d}
	r.g = new(big.Int).GCD(nil, nil, new(big.Int).Abs(n), new(big.Int).Abs(d))
	r.numerator = new(big.Int).Mul(new(big.Int).Quo(n, r.g), big.NewInt(int64(d.Sign())))
	r.denominator = new(big.Int).Quo(new(big.Int).Abs(d), r.g)
	return r
}

func (r *Rational) Numerator() *big.Int   { return r.numerator }
func (r *Rational) Denominator() *big.Int { return r.denominator }

func (r *Rational) Plus(that *Rational) *Rational {
	newNum := new(big.Int).Add(
		new(big.Int).Mul(r.numerator, that.denominator),
		new(big.Int).Mul(that.numerator, r.denominator))
	newDen := new(big.Int).Mul(r.denominator, that.denominator)
	return NewRational(newNum, newDen)
}

func (r *Rational) Minus(that *Rational) *Rational {
	return r.Plus(that.Unary_Minus())
}

func (r *Rational) Unary_Minus() *Rational {
	return NewRational(new(big.Int).Neg(r.numerator), r.denominator)
}

func (r *Rational) Abs() *Rational {
	return NewRational(new(big.Int).Abs(r.numerator), r.denominator)
}

func (r *Rational) Signum() *Rational {
	return NewRational(big.NewInt(int64(r.numerator.Sign())), big.NewInt(1))
}

func (r *Rational) Times(that *Rational) *Rational {
	return NewRational(
		new(big.Int).Mul(r.numerator, that.numerator),
		new(big.Int).Mul(r.denominator, that.denominator))
}

func (r *Rational) Div(that *Rational) *Rational {
	return r.Times(that.Inverse())
}

func (r *Rational) Inverse() *Rational {
	return NewRational(r.denominator, r.numerator)
}

// Compare is the compare method (Ordered[Rational]).
func (r *Rational) Compare(that *Rational) int {
	return new(big.Int).Sub(
		new(big.Int).Mul(r.numerator, that.denominator),
		new(big.Int).Mul(that.numerator, r.denominator)).Sign()
}

// CompareTo, Lt, Gt, Le, Ge are the Ordered[Rational] members derived from compare.
func (r *Rational) CompareTo(that *Rational) int { return r.Compare(that) }
func (r *Rational) Lt(that *Rational) bool       { return r.Compare(that) < 0 }
func (r *Rational) Gt(that *Rational) bool       { return r.Compare(that) > 0 }
func (r *Rational) Le(that *Rational) bool       { return r.Compare(that) <= 0 }
func (r *Rational) Ge(that *Rational) bool       { return r.Compare(that) >= 0 }

func (r *Rational) Equals(obj any) bool {
	that, ok := obj.(*Rational)
	return ok && r.numerator.Cmp(that.numerator) == 0 && r.denominator.Cmp(that.denominator) == 0
}

func (r *Rational) HashCode() int32 {
	return Common.GenerateHashCode(r.n, r.d)
}

func (r *Rational) String() string {
	return r.str.Get(func() string {
		return fmt.Sprintf("%s/%s", r.numerator.String(), r.denominator.String())
	})
}

// Counterexample_RationalObjT is the companion object Rational of the counterexample helper.
type Counterexample_RationalObjT struct {
	zero *Rational
	one  *Rational
}

var Counterexample_RationalObj = &Counterexample_RationalObjT{
	zero: NewRational(big.NewInt(0), big.NewInt(1)),
	one:  NewRational(big.NewInt(1), big.NewInt(1)),
}

func (o *Counterexample_RationalObjT) Zero() *Rational { return o.zero }
func (o *Counterexample_RationalObjT) One() *Rational  { return o.one }

func (*Counterexample_RationalObjT) Apply(numer, denom *big.Int) *Rational {
	return NewRational(numer, denom)
}

func (*Counterexample_RationalObjT) Unapply(r *Rational) rt.Option[rt.Tuple2[*big.Int, *big.Int]] {
	return rt.Some(rt.T2(r.numerator, r.denominator))
}

// counterexampleMkString is the Scala mkString(start, sep, end) over already rendered parts.
func counterexampleMkString(parts []string, start, sep, end string) string {
	return start + strings.Join(parts, sep) + end
}

// counterexamplePermString renders Option[Rational] as `getOrElse("#undefined").toString`.
func counterexamplePermString(p rt.Option[*Rational]) string {
	if r, ok := p.Unpack(); ok {
		return r.String()
	}
	return "#undefined"
}

// counterexampleInsidePredBody renders the entries of an inside-predicate map as
// mkString("{\n   ", "\n   ", "\n}") of "key --> value".
func counterexampleInsidePredBody(m rt.Map[Exp, ModelEntry]) string {
	entries := m.Entries()
	parts := make([]string, 0, len(entries))
	for _, x := range entries {
		parts = append(parts, rt.Str(x.F1)+" --> "+rt.Str(x.F2))
	}
	return counterexampleMkString(parts, "{\n   ", "\n   ", "\n}")
}

// counterexampleInsidePredString is the optional inside-predicate suffix of PredResolvedEntry.toString.
func counterexampleInsidePredString(p rt.Option[rt.Map[Exp, ModelEntry]]) string {
	if m, ok := p.Unpack(); ok && m.NonEmpty() {
		return counterexampleInsidePredBody(m)
	}
	return ""
}
