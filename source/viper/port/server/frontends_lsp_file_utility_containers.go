// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/utility/Containers.scala

package server

import (
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

type StageContainer[K, V, I any] interface {
	Is_StageContainer()
	ResetCount() int
	SetResetCount(resetCount int)
	Reset()
	InnerReset()
	Add(v V) rt.Tuple2[int, I]
	InnerAdd(v V) I
	Get(k K) []V
	Update(i rt.Tuple2[int, I], f func(V) V) bool
	InnerUpdate(i I, f func(V) V) bool
	All() []V
	FilterInPlace(p func(V) bool)
}

type StageContainerBase[K, V, I any] struct {
	rt.SelfHolder
	resetCount int
}

func (*StageContainerBase[K, V, I]) Is_StageContainer()           {}
func (b *StageContainerBase[K, V, I]) ResetCount() int              { return b.resetCount }
func (b *StageContainerBase[K, V, I]) SetResetCount(resetCount int) { b.resetCount = resetCount }
func (b *StageContainerBase[K, V, I]) Reset() {
	b.resetCount += 1
	b.Self().(StageContainer[K, V, I]).InnerReset()
}
func (b *StageContainerBase[K, V, I]) Add(v V) rt.Tuple2[int, I] {
	return rt.T2(b.resetCount, b.Self().(StageContainer[K, V, I]).InnerAdd(v))
}
func (b *StageContainerBase[K, V, I]) Update(i rt.Tuple2[int, I], f func(V) V) bool {
	if i.F1 == b.resetCount {
		return b.Self().(StageContainer[K, V, I]).InnerUpdate(i.F2, f)
	}
	return false
}

// stageBufferFilterInPlace is ArrayBuffer.filterInPlace: `p` runs once per element, in order.
func stageBufferFilterInPlace[V any](b *rt.Buffer[V], p func(V) bool) {
	kept := rt.Filter(b.ToSeq(), p)
	b.Clear()
	b.Append(kept...)
}

type StageArrayContainer[V any] struct {
	StageContainerBase[struct{}, V, int]
	array *rt.Buffer[V]
}

func NewStageArrayContainer[V any]() *StageArrayContainer[V] {
	x := &StageArrayContainer[V]{array: rt.NewBuffer[V]()}
	x.InitSelf(x)
	return x
}
func (*StageArrayContainer[V]) ProductPrefix() string  { return "StageArrayContainer" }
func (*StageArrayContainer[V]) ProductElements() []any { return nil }
func (x *StageArrayContainer[V]) InnerReset()            { x.array.Clear() }
func (x *StageArrayContainer[V]) InnerAdd(v V) int {
	x.array.Append(v)
	return x.array.Len() - 1
}
func (x *StageArrayContainer[V]) Get(k struct{}) []V { return x.array.ToSeq() }
func (x *StageArrayContainer[V]) InnerUpdate(i int, f func(V) V) bool {
	x.array.SetAt(i, f(x.array.At(i)))
	return true
}
func (x *StageArrayContainer[V]) All() []V                     { return x.array.ToSeq() }
func (x *StageArrayContainer[V]) FilterInPlace(p func(V) bool) { stageBufferFilterInPlace(x.array, p) }

type StageArrayContainerObjT struct{ _ byte }

var StageArrayContainerObj = &StageArrayContainerObjT{}

// ArrayContainer is the type alias StageArrayContainer.ArrayContainer.
type ArrayContainer[V interface {
	HasRangePositions
	BelongsToFile
}, U any] = LspContainer[*StageArrayContainer[V], struct{}, V, int, U]

func (*StageArrayContainerObjT) Default[V any]() func() *StageArrayContainer[V] {
	return func() *StageArrayContainer[V] { return NewStageArrayContainer[V]() }
}

type StageRangeContainer[V SelectableInBound] struct {
	StageContainerBase[boundRangeKey, V, rt.Tuple2[rt.Option[string], int]]
	// Has a `scope` bound
	localKeyword *rt.MutMap[string, *rt.Buffer[V]]
	local        *rt.Buffer[V]
}

func NewStageRangeContainer[V SelectableInBound]() *StageRangeContainer[V] {
	x := &StageRangeContainer[V]{localKeyword: rt.NewMutMap[string, *rt.Buffer[V]](), local: rt.NewBuffer[V]()}
	x.InitSelf(x)
	return x
}
func (*StageRangeContainer[V]) ProductPrefix() string                           { return "StageRangeContainer" }
func (*StageRangeContainer[V]) ProductElements() []any                          { return nil }
func (x *StageRangeContainer[V]) LocalKeyword() *rt.MutMap[string, *rt.Buffer[V]] { return x.localKeyword }
func (x *StageRangeContainer[V]) Local() *rt.Buffer[V]                            { return x.local }
func (x *StageRangeContainer[V]) InnerReset() {
	x.localKeyword.Clear()
	x.local.Clear()
}
func (x *StageRangeContainer[V]) InnerAdd(v V) rt.Tuple2[rt.Option[string], int] {
	if k, ok := v.Bound().(SelectionBoundKeywordTrait); ok {
		array := x.localKeyword.GetOrElseUpdate(k.Keyword(), func() *rt.Buffer[V] { return rt.NewBuffer[V]() })
		array.Append(v)
		return rt.T2(rt.Some(k.Keyword()), array.Len()-1)
	}
	x.local.Append(v)
	return rt.T2(rt.None[string](), x.local.Len()-1)
}
func (x *StageRangeContainer[V]) Filter(position rt.Option[*LSPPosition], strictPosition bool, v V) bool {
	if s, ok := v.Bound().(SelectionBoundScopeTrait); ok {
		range_ := Common.ToRange(s.Scope())
		if strictPosition {
			range_.End.Character = range_.End.Character - 1
		}
		return position.IsDefined() && Common.ContainsPosition(range_, position.Get()) == 0
	}
	return true
}
func (x *StageRangeContainer[V]) Get(k boundRangeKey) []V {
	position, keyword, strictPosition := k.F1, k.F2, k.F3
	var keywordMatches []V
	if kw, ok := keyword.Unpack(); ok {
		if matches, found := x.localKeyword.Lookup(kw.F1); found {
			keywordMatches = matches.ToSeq()
		}
	}
	all := rt.Concat(x.local.ToSeq(), keywordMatches)
	return rt.Filter(all, func(v V) bool { return x.Filter(position, strictPosition, v) })
}
func (x *StageRangeContainer[V]) InnerUpdate(i rt.Tuple2[rt.Option[string], int], f func(V) V) bool {
	a := x.local
	if keyword, ok := i.F1.Unpack(); ok {
		a = x.localKeyword.Apply(keyword)
	}
	oldV := a.At(i.F2)
	newV := f(oldV)
	rt.Assert(rt.Equal(newV.Bound(), oldV.Bound()), func() string {
		return "Cannot update to new element with a different bound"
	})
	a.SetAt(i.F2, newV)
	return true
}
func (x *StageRangeContainer[V]) All() []V {
	return rt.Concat(x.local.ToSeq(), rt.FlatMap(x.localKeyword.Values(), (*rt.Buffer[V]).ToSeq))
}
func (x *StageRangeContainer[V]) FilterInPlace(p func(V) bool) {
	stageBufferFilterInPlace(x.local, p)
	for _, g := range x.localKeyword.Values() {
		stageBufferFilterInPlace(g, p)
	}
	x.localKeyword.FilterInPlace(func(_ string, g *rt.Buffer[V]) bool { return g.NonEmpty() })
}

type StageRangeContainerObjT struct{ _ byte }

var StageRangeContainerObj = &StageRangeContainerObjT{}

// RangeContainer is the type alias StageRangeContainer.RangeContainer.
type RangeContainer[V interface {
	HasRangePositions
	SelectableInBound
}, U any] = LspContainer[*StageRangeContainer[V], boundRangeKey, V, rt.Tuple2[rt.Option[string], int], U]

func (*StageRangeContainerObjT) Default[V SelectableInBound]() func() *StageRangeContainer[V] {
	return func() *StageRangeContainer[V] { return NewStageRangeContainer[V]() }
}

type StageSuggestableContainer[V SuggestableInBound] struct {
	StageContainerBase[suggestableKey, V, rt.Map[rt.Option[SuggestionScope], int]]
	perScope    *rt.MutMap[SuggestionScope, *rt.Buffer[V]]
	onCharMatch *rt.Buffer[V]
}

func NewStageSuggestableContainer[V SuggestableInBound]() *StageSuggestableContainer[V] {
	x := &StageSuggestableContainer[V]{perScope: rt.NewMutMap[SuggestionScope, *rt.Buffer[V]](), onCharMatch: rt.NewBuffer[V]()}
	x.InitSelf(x)
	return x
}
func (*StageSuggestableContainer[V]) ProductPrefix() string  { return "StageSuggestableContainer" }
func (*StageSuggestableContainer[V]) ProductElements() []any { return nil }
func (x *StageSuggestableContainer[V]) PerScope() *rt.MutMap[SuggestionScope, *rt.Buffer[V]] {
	return x.perScope
}
func (x *StageSuggestableContainer[V]) OnCharMatch() *rt.Buffer[V] { return x.onCharMatch }
func (x *StageSuggestableContainer[V]) InnerReset() {
	x.perScope.Clear()
	x.onCharMatch.Clear()
}
func (x *StageSuggestableContainer[V]) InnerAdd(v V) rt.Map[rt.Option[SuggestionScope], int] {
	var indices []rt.Tuple2[rt.Option[SuggestionScope], int]
	if v.SuggestionBound().Starting().IsDefined() {
		x.onCharMatch.Append(v)
		indices = append(indices, rt.T2(rt.None[SuggestionScope](), x.onCharMatch.Len()-1))
	}
	for _, s := range v.SuggestionBound().Scope().Entries() {
		array := x.perScope.GetOrElseUpdate(s.F1, func() *rt.Buffer[V] { return rt.NewBuffer[V]() })
		array.Append(v)
		indices = append(indices, rt.T2(rt.Some(s.F1), array.Len()-1))
	}
	return rt.MapOf(indices...)
}
func (x *StageSuggestableContainer[V]) Filter(position rt.Option[*LSPPosition], char rune, v V) bool {
	// None (no restriction on the preceding character) counts as a match.
	if !v.SuggestionBound().Starting().Forall(func(m rt.Map[rune, int8]) bool { return m.Contains(char) }) {
		return false
	}
	if s, ok := v.Bound().(SelectionBoundScopeTrait); ok {
		return position.IsDefined() && Common.ContainsPosition(Common.ToRange(s.Scope()), position.Get()) == 0
	}
	return true
}
func (x *StageSuggestableContainer[V]) Get(k suggestableKey) []V {
	scope, position, char := k.F1, k.F2, k.F3
	ocms := rt.Filter(x.onCharMatch.ToSeq(), func(ocm V) bool {
		return !ocm.SuggestionBound().Scope().Contains(scope) &&
			ocm.SuggestionBound().Starting().Get().Contains(char)
	})
	var scoped []V
	if array, ok := x.perScope.Lookup(scope); ok {
		scoped = rt.Filter(array.ToSeq(), func(v V) bool { return x.Filter(position, char, v) })
	}
	all := rt.Concat(ocms, scoped)
	return rt.Filter(all, func(v V) bool {
		r, hasRange := v.SuggestionBound().Range().Unpack()
		pos, hasPosition := position.Unpack()
		if !hasRange || !hasPosition {
			return true
		}
		range_ := Common.ToRange(r)
		range_.End.Character = range_.End.Character - 1
		return Common.ContainsPosition(range_, pos) == 0
	})
}
func (x *StageSuggestableContainer[V]) InnerUpdate(i rt.Map[rt.Option[SuggestionScope], int], f func(V) V) bool {
	index := func(i rt.Option[SuggestionScope]) *rt.Buffer[V] {
		if scope, ok := i.Unpack(); ok {
			return x.perScope.Apply(scope)
		}
		return x.onCharMatch
	}
	entries := i.Entries()
	if len(entries) > 0 {
		h := entries[0]
		oldV := index(h.F1).At(h.F2)
		newV := f(oldV)
		rt.Assert(rt.Equal(newV.SuggestionBound(), oldV.SuggestionBound()), func() string {
			return "Cannot update to new element with a different bound"
		})
		for _, h := range entries {
			index(h.F1).SetAt(h.F2, newV)
		}
	}
	return true
}
func (x *StageSuggestableContainer[V]) All() []V {
	return rt.FlatMap(x.perScope.Values(), (*rt.Buffer[V]).ToSeq)
}
func (x *StageSuggestableContainer[V]) FilterInPlace(p func(V) bool) {
	for _, g := range x.perScope.Values() {
		stageBufferFilterInPlace(g, p)
	}
	x.perScope.FilterInPlace(func(_ SuggestionScope, g *rt.Buffer[V]) bool { return g.NonEmpty() })
}

type StageSuggestableContainerObjT struct{ _ byte }

var StageSuggestableContainerObj = &StageSuggestableContainerObjT{}

// SuggestableContainer is the type alias StageSuggestableContainer.SuggestableContainer.
type SuggestableContainer[V interface {
	HasRangePositions
	SuggestableInBound
}, U any] = LspContainer[*StageSuggestableContainer[V], suggestableKey, V, rt.Map[rt.Option[SuggestionScope], int], U]

func (*StageSuggestableContainerObjT) Default[V SuggestableInBound]() func() *StageSuggestableContainer[V] {
	return func() *StageSuggestableContainer[V] { return NewStageSuggestableContainer[V]() }
}

// AnyLspContainer is the existential type LspContainer[_, _, _, _, _].
type AnyLspContainer interface {
	Is_LspContainer()
	OnUpdate() func()
	ExpandOnBorder() bool
	ResetAll()
	Reset(first bool)
	ResetModifiedFlag()
	UpdatePositions(range_ *LSPRange, text string)
}

type LspContainer[C StageContainer[K, V, I], K any, V HasRangePositions, I, U any] struct {
	translator     Translates[V, U, K]
	onUpdate       func()
	expandOnBorder bool
	parseTypeck_   C
	verify_        C
}

func NewLspContainer[C StageContainer[K, V, I], K any, V HasRangePositions, I, U any](translator Translates[V, U, K], onUpdate func(), expandOnBorder bool, initial func() C) *LspContainer[C, K, V, I, U] {
	return &LspContainer[C, K, V, I, U]{translator: translator, onUpdate: onUpdate, expandOnBorder: expandOnBorder,
		parseTypeck_: initial(), verify_: initial()}
}
func (*LspContainer[C, K, V, I, U]) Is_LspContainer()                  {}
func (*LspContainer[C, K, V, I, U]) ProductPrefix() string             { return "LspContainer" }
func (x *LspContainer[C, K, V, I, U]) ProductElements() []any            { return []any{x.translator, x.onUpdate, x.expandOnBorder} }
func (x *LspContainer[C, K, V, I, U]) Translator() Translates[V, U, K]   { return x.translator }
func (x *LspContainer[C, K, V, I, U]) OnUpdate() func()                  { return x.onUpdate }
func (x *LspContainer[C, K, V, I, U]) ExpandOnBorder() bool              { return x.expandOnBorder }
func (x *LspContainer[C, K, V, I, U]) parseTypeck() C                    { return x.parseTypeck_ }
func (x *LspContainer[C, K, V, I, U]) verify() C                         { return x.verify_ }
func (x *LspContainer[C, K, V, I, U]) toPhase(first bool) C {
	if first {
		return x.parseTypeck()
	}
	return x.verify()
}

func (x *LspContainer[C, K, V, I, U]) ResetAll() {
	x.parseTypeck().Reset()
	x.verify().Reset()
	x.onUpdate()
}
func (x *LspContainer[C, K, V, I, U]) Reset(first bool) {
	x.toPhase(first).Reset()
	x.onUpdate()
}

func (x *LspContainer[C, K, V, I, U]) Receive(first bool, v V) rt.Tuple2[int, I] {
	return x.toPhase(first).Add(v)
}
func (x *LspContainer[C, K, V, I, U]) Update(first bool, i rt.Tuple2[int, I], f func(V) V) bool {
	return x.toPhase(first).Update(i, f)
}

func (x *LspContainer[C, K, V, I, U]) Get(k K, log *logging.Logger) []U {
	return x.translator.Translate2(rt.Concat(x.parseTypeck().Get(k), x.verify().Get(k)), k, log)
}
func (x *LspContainer[C, K, V, I, U]) All(f func(V) bool) []V {
	return rt.Filter(rt.Concat(x.parseTypeck().All(), x.verify().All()), f)
}

// ResetModifiedFlag: If a range position is aliased, we do not want to update it twice
func (x *LspContainer[C, K, V, I, U]) ResetModifiedFlag() {
	for _, v := range x.parseTypeck().All() {
		for _, pos := range v.RangePositions() {
			pos.SetModified(false)
		}
	}
	for _, v := range x.verify().All() {
		for _, pos := range v.RangePositions() {
			pos.SetModified(false)
		}
	}
}

// UpdatePositions updates the positions of semantic tokens after a change in the file
//
// range_: Replaced (deleted) range
// text: Newly inserted (added) text
func (x *LspContainer[C, K, V, I, U]) UpdatePositions(range_ *LSPRange, text string) {
	lines := strings.Split(text, "\n")
	newEndLine := range_.Start.Line + len(lines) - 1
	deltaLines := newEndLine - range_.End.Line
	startCharacter := 0
	if len(lines) == 1 {
		startCharacter = range_.Start.Character
	}
	newEndCharacter := startCharacter + len(fileContentUTF16(rt.Last(lines)))
	deltaChars := newEndCharacter - range_.End.Character
	endLine := range_.End.Line

	// Remove overlapping semantic tokens and update positions of those after change
	shiftEnd := func(pos *RangePosition, end *LSPPosition) {
		if end.Line == endLine {
			pos.ShiftEnd(deltaLines, deltaChars)
		} else {
			pos.ShiftEnd(deltaLines, 0)
		}
	}
	shiftStart := func(pos *RangePosition, start *LSPPosition) {
		if start.Line == endLine {
			pos.ShiftStart(deltaLines, deltaChars)
		} else {
			pos.ShiftStart(deltaLines, 0)
		}
	}

	for _, buffer := range []C{x.parseTypeck(), x.verify()} {
		buffer.FilterInPlace(func(v V) bool {
			positions := v.RangePositions()
			overlapped := false
			for _, pos := range positions {
				if pos.Modified() || overlapped {
					continue
				}
				pos.SetModified(true)
				pRange := Common.ToRange(pos)
				cmp := Common.CompareRange(pRange, range_)
				switch cmp {
				case -4:
				case -3, -2:
					if x.expandOnBorder && deltaLines == 0 {
						pos.ShiftEnd(newEndLine-pRange.End.Line, newEndCharacter-pRange.End.Character)
					} else {
						pos.ShiftEnd(range_.Start.Line-pRange.End.Line, range_.Start.Character-pRange.End.Character)
					}
				case -1:
					overlapped = true
				case 0:
					overlapped = true
				case 1:
					shiftEnd(pos, pRange.End)
				case 2, 3:
					if x.expandOnBorder {
						pos.ShiftStart(range_.Start.Line-pRange.Start.Line, range_.Start.Character-pRange.Start.Character)
					} else {
						pos.ShiftStart(newEndLine-pRange.Start.Line, newEndCharacter-pRange.Start.Character)
					}
					shiftEnd(pos, pRange.End)
				case 4:
					shiftStart(pos, pRange.Start)
					shiftEnd(pos, pRange.End)
				default:
				}
			}
			return !overlapped
		})
	}
}
