// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/verifier/Verifier.scala

package silicon

import (
	"fmt"
	"strings"
	"sync/atomic"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Logger is com.typesafe.scalalogging.Logger.
type Logger = *logging.Logger

// AtomicInteger is java.util.concurrent.atomic.AtomicInteger (the members used by Silicon).
type AtomicInteger struct {
	value atomic.Int64
}

func NewAtomicInteger(initialValue int) *AtomicInteger {
	x := &AtomicInteger{}
	x.value.Store(int64(initialValue))
	return x
}

func (x *AtomicInteger) Get() int             { return int(x.value.Load()) }
func (x *AtomicInteger) Set(newValue int)     { x.value.Store(int64(newValue)) }
func (x *AtomicInteger) GetAndIncrement() int { return int(x.value.Add(1) - 1) }
func (x *AtomicInteger) IncrementAndGet() int { return int(x.value.Add(1)) }

// Verifier is the trait viper.silicon.verifier.Verifier.
type Verifier interface {
	Is_Verifier()

	UniqueId() string

	SymbExLog() MemberSymbExLogger
	OpenSymbExLogger(member silver.Member)
	Logger() *logging.Logger
	Reporter() silver.Reporter
	Counter(id any) *Counter

	Decider() Decider
	SymbolConverter() SymbolConverter
	StateFormatter() StateFormatter
	IdentifierFactory() IdentifierFactory
	ChunkFactory() ChunkFactory
	TriggerGenerator() *TriggerGenerator
	AxiomRewriter() *AxiomRewriter
	QuantifierSupporter() QuantifierSupporter
	SnapshotSupporter() SnapshotSupporter
	StateConsolidator(s *State) StateConsolidationRules

	HeapSupporter() HeapSupportRules

	VerificationPoolManager() VerificationPoolManager

	ErrorsReportedSoFar() *AtomicInteger

	GetDebugOldLabel(s *State, pos silver.Position, h rt.Option[Heap]) string
	GetDebugHeapLabel(s *State, h rt.Option[Heap]) rt.Option[string]
	RecordHeap(s *State, parentLabel string, cause HeapCause, oldPCS PathConditionStack) *State
	RecordHeap2(s *State, currentLabel string, parentLabel string, cause HeapCause, oldPCS PathConditionStack) *State
	StartKeyHeap(s *State, parentLabel string, cause HeapCause) *State
	RecordIntermediateHeap(s *State) *State
	RecordIntermediateHeap2(s *State, cause HeapCause) *State
	FinishKeyHeap(s *State) *State
	MergeHeapRecord(s *State, kv rt.Tuple2[string, *HeapRecord]) *State

	ReportFurtherErrors() bool
}

// VerifierBase holds the state and the concrete members of the trait Verifier. It is mixed into classes whose main
// chain already holds rt.SelfHolder, hence it keeps its own reference to the verifier.
type VerifierBase struct {
 sourceVerifier *sourceBaseVerifierOwner
	thisVerifier        Verifier
	errorsReportedSoFar *AtomicInteger
	heapRecorder_       rt.Lazy[*DebugHeapRecorder]
}

// InitVerifier initialises the trait base.
func (b *VerifierBase) InitVerifier(self Verifier) { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	b.thisVerifier = self
	b.errorsReportedSoFar = NewAtomicInteger(0)
}

func (*VerifierBase) Is_Verifier() {}

func (b *VerifierBase) ErrorsReportedSoFar() *AtomicInteger { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})}; return b.errorsReportedSoFar }

func (b *VerifierBase) heapRecorder() *DebugHeapRecorder { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder_.Get(func() *DebugHeapRecorder { return NewDebugHeapRecorder() })
}

func (b *VerifierBase) GetDebugOldLabel(s *State, pos silver.Position, h rt.Option[Heap]) string { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().GetDebugOldLabel(s, b.thisVerifier, pos, h)
}

func (b *VerifierBase) GetDebugHeapLabel(s *State, h rt.Option[Heap]) rt.Option[string] { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().GetDebugHeapLabel(s, b.thisVerifier, h)
}

func (b *VerifierBase) RecordHeap(s *State, parentLabel string, cause HeapCause, oldPCS PathConditionStack) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().RecordHeap(s, b.thisVerifier, rt.None[string](), parentLabel, cause, oldPCS, b.thisVerifier.Decider().Pcs().Duplicate())
}

func (b *VerifierBase) RecordHeap2(s *State, currentLabel string, parentLabel string, cause HeapCause, oldPCS PathConditionStack) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().RecordHeap(s, b.thisVerifier, rt.Some(currentLabel), parentLabel, cause, oldPCS, b.thisVerifier.Decider().Pcs().Duplicate())
}

func (b *VerifierBase) StartKeyHeap(s *State, parentLabel string, cause HeapCause) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().StartKeyHeap(s, parentLabel, cause, b.thisVerifier.Decider().Pcs().Duplicate())
}

func (b *VerifierBase) RecordIntermediateHeap(s *State) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().RecordIntermediateHeap(s, b.thisVerifier, b.thisVerifier.Decider().Pcs().Duplicate(), rt.None[HeapCause]())
}

func (b *VerifierBase) RecordIntermediateHeap2(s *State, cause HeapCause) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().RecordIntermediateHeap(s, b.thisVerifier, b.thisVerifier.Decider().Pcs().Duplicate(), rt.Some(cause))
}

func (b *VerifierBase) FinishKeyHeap(s *State) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().FinishKeyHeap(s, b.thisVerifier, b.thisVerifier.Decider().Pcs().Duplicate())
}

func (b *VerifierBase) MergeHeapRecord(s *State, kv rt.Tuple2[string, *HeapRecord]) *State { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return b.heapRecorder().MergeHeapRecord(s, kv.F1, kv.F2)
}

func (b *VerifierBase) ReportFurtherErrors() bool { if b.sourceVerifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Verifier trait native entry held"})};
	return VerifierObj.Config().NumberOfErrorsToReport().Apply() > b.thisVerifier.ErrorsReportedSoFar().Get() ||
		VerifierObj.Config().NumberOfErrorsToReport().Apply() == 0
}

// VerifierObjT is the object viper.silicon.verifier.Verifier.
type VerifierObjT struct {
	config_ *Config
}

var VerifierObj = &VerifierObjT{}

func (*VerifierObjT) PRE_STATE_LABEL() string { return "old" }

func (*VerifierObjT) MAGIC_WAND_LHS_STATE_LABEL() string { return silver.LabelledOldObj.LhsOldLabel() }

func (o *VerifierObjT) Config() *Config { return o.config_ }

/*private*/
func (o *VerifierObjT) SetConfig(config *Config) { o.config_ = config }

// VerifierComponent is trait VerifierComponent { this: Verifier => }. The self type is part of the interface, such that
// components can use the members of the verifier they are mixed into.
type VerifierComponent interface {
	Verifier
	Is_VerifierComponent()
}

type DebugHeapRecorder struct {
	debugHeapCounter *AtomicInteger
}

func NewDebugHeapRecorder() *DebugHeapRecorder {
	return &DebugHeapRecorder{debugHeapCounter: NewAtomicInteger(0)}
}

// Returns Left for an existing label or Right when it made a new label.
func (r *DebugHeapRecorder) getOrMakeHeapLabel(s *State, v Verifier, h rt.Option[Heap]) rt.Either[string, string] {
	if label, ok := r.GetDebugHeapLabel(s, v, h).Unpack(); ok {
		return rt.Left[string, string](label)
	}
	counter := r.debugHeapCounter.GetAndIncrement()
	return rt.Right[string, string](fmt.Sprintf("debug@%d", counter))
}

/** Returns debug label for the current expression in the given heap.
  * @param s the current state
  * @param pos the position of the current expression
  * @param h the heap to consider, if not the heap from state s
  */
func (r *DebugHeapRecorder) GetDebugOldLabel(s *State, v Verifier, pos silver.Position, h rt.Option[Heap]) string {
	var posString string
	if column, ok := pos.(silver.HasLineColumn); ok {
		posString = fmt.Sprintf("l:%d.%d", column.Line(), column.Column())
	} else {
		posString = "l:unknown"
	}
	heapLabel := r.GetDebugHeapLabel(s, v, h).GetOrElse(func() string { return "unrecordedHeap" })
	return heapLabel + "#" + posString
}

/** Returns the label for a given heap, or None if the heap has not been recorded.
  * In case of multiple matches, prefer labelled key heaps then debug key heaps, then tempHeaps, then childrenHeaps.
  */
func (r *DebugHeapRecorder) GetDebugHeapLabel(s *State, v Verifier, h rt.Option[Heap]) rt.Option[string] {
	heap := h.GetOrElse(func() Heap { return MagicWandSupporter.GetEvalHeap(s, v) })

	equalKeyHeaps := []string{}
	for _, kv := range s.DebugOldHeaps().Entries() {
		if heap.EqualChunks(kv.F2.Heap()) {
			equalKeyHeaps = append(equalKeyHeaps, kv.F1)
		}
	}
	debugs, labelled := rt.Partition(equalKeyHeaps, func(label string) bool { return strings.Contains(label, "debug") })

	if len(labelled) != 0 {
		return rt.LastOption(labelled)
	} else if len(debugs) != 0 {
		return rt.LastOption(debugs)
	}

	equalIntermediateHeaps := func(heaps rt.Map[string, *IntermediateHeapRecord]) []string {
		labels := []string{}
		for _, kv := range heaps.Entries() {
			if heap.EqualChunks(kv.F2.Heap()) {
				labels = append(labels, kv.F1)
			}
		}
		return labels
	}

	equalChildHeaps := rt.FlatMap(s.DebugOldHeaps().Entries(), func(kv rt.Tuple2[string, *HeapRecord]) []string {
		return equalIntermediateHeaps(kv.F2.IntermediateHeaps())
	})
	equalTempHeaps := []string{}
	if temp, ok := s.TemporaryHeapRecord().Unpack(); ok {
		equalTempHeaps = equalIntermediateHeaps(temp.F4)
	}
	return rt.HeadOption(rt.Concat(equalChildHeaps, equalTempHeaps))
}

func (r *DebugHeapRecorder) branchCondDiff(oldPCS PathConditionStack, newPCS PathConditionStack) []rt.Tuple2[silver.Exp, Term] {
	branchConds := func(pcs PathConditionStack) []rt.Tuple2[silver.Exp, Term] {
		exps := rt.Map1(pcs.BranchConditionExps(), func(bc rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp { return bc.F1 })
		return rt.Zip(exps, pcs.BranchConditions())
	}
	oldBranchConds := branchConds(oldPCS)
	currentBranchConds := branchConds(newPCS)
	return rt.FilterNot(currentBranchConds, func(bc rt.Tuple2[silver.Exp, Term]) bool { return rt.Contains(oldBranchConds, bc) })
}

// Record a heap as a key heap with no intermediates
func (r *DebugHeapRecorder) RecordHeap(s *State, v Verifier, currentLabel rt.Option[string], parentLabel string, cause HeapCause,
	oldPCS PathConditionStack, newPCS PathConditionStack) *State {
	// Scala: lazy val branchConds, lazy val heapRecord; each path below uses the record at most once
	heapRecord := func() *HeapRecord {
		return NewHeapRecord(MagicWandSupporter.GetEvalHeap(s, v), parentLabel, cause, r.branchCondDiff(oldPCS, newPCS), rt.EmptyMap[string, *IntermediateHeapRecord]())
	}

	if label, ok := currentLabel.Unpack(); ok {
		return s.Copy(func(c *StateFields) { c.debugOldHeaps = s.DebugOldHeaps().Updated(label, heapRecord()) })
	}
	newLabel := r.getOrMakeHeapLabel(s, v, rt.None[Heap]())
	if newLabel.IsLeft() {
		return s // Don't overwrite existing label
	}
	return s.Copy(func(c *StateFields) { c.debugOldHeaps = s.DebugOldHeaps().Updated(newLabel.RightGet(), heapRecord()) })
}

func (r *DebugHeapRecorder) StartKeyHeap(s *State, parentLabel string, cause HeapCause, pcs PathConditionStack) *State {
	return s.Copy(func(c *StateFields) {
		c.temporaryHeapRecord = rt.Some(rt.T4(parentLabel, cause, pcs, rt.EmptyMap[string, *IntermediateHeapRecord]()))
	})
}

func (r *DebugHeapRecorder) RecordIntermediateHeap(s *State, v Verifier, newPCS PathConditionStack, cause rt.Option[HeapCause]) *State {
	rt.Assert(s.IsRecordingHeaps(), func() string { return "recordIntermediateHeap called but no temporaryHeapRecord" })
	newLabel := r.getOrMakeHeapLabel(s, v, rt.None[Heap]())
	if newLabel.IsLeft() {
		return s
	}
	h := MagicWandSupporter.GetEvalHeap(s, v)
	temp := s.TemporaryHeapRecord().Get()
	parentLabel, parentCause, oldPCS, interHeaps := temp.F1, temp.F2, temp.F3, temp.F4
	newInterHeap := NewIntermediateHeapRecord(h, cause, r.branchCondDiff(oldPCS, newPCS))
	newTemp := rt.T4(parentLabel, parentCause, oldPCS, interHeaps.Updated(newLabel.RightGet(), newInterHeap))
	return s.Copy(func(c *StateFields) { c.temporaryHeapRecord = rt.Some(newTemp) })
}

func (r *DebugHeapRecorder) FinishKeyHeap(s *State, v Verifier, newPCS PathConditionStack) *State {
	rt.Assert(s.IsRecordingHeaps(), func() string { return "finishKeyHeap called but no temporaryHeapRecord" })
	temp := s.TemporaryHeapRecord().Get()
	parentLabel, cause, oldPCS, interHeaps := temp.F1, temp.F2, temp.F3, temp.F4
	h := MagicWandSupporter.GetEvalHeap(s, v)

	withKeyHeap := func(label string, record *HeapRecord) *State {
		return s.Copy(func(c *StateFields) {
			c.debugOldHeaps = s.DebugOldHeaps().Updated(label, record)
			c.temporaryHeapRecord = rt.None[stateTemporaryRecord]()
		})
	}

	label := r.getOrMakeHeapLabel(s, v, rt.None[Heap]())
	if label.IsLeft() {
		existingLabel := label.LeftGet()
		if interHeaps.Contains(existingLabel) {
			// If the current heap is in the temporary record, promote it to a key heap
			keyHeap := NewHeapRecord(h, parentLabel, cause, r.branchCondDiff(oldPCS, newPCS), interHeaps.Removed(existingLabel))
			return withKeyHeap(existingLabel, keyHeap)
		} else if s.DebugOldHeaps().Contains(existingLabel) {
			// The current heap is an existing heap, so add any new children to that heap
			existingRecord := s.DebugOldHeaps().Apply(existingLabel)
			updatedRecord := existingRecord.Copy(existingRecord.IntermediateHeaps().PlusPlus(interHeaps))
			return withKeyHeap(existingLabel, updatedRecord)
		}
		// If the current heap is only recorded as a child, just record it again as a key heap
		keyHeap := NewHeapRecord(h, parentLabel, cause, r.branchCondDiff(oldPCS, newPCS), interHeaps)
		return withKeyHeap(existingLabel, keyHeap)
	}
	keyHeap := NewHeapRecord(h, parentLabel, cause, r.branchCondDiff(oldPCS, newPCS), interHeaps)
	return withKeyHeap(label.RightGet(), keyHeap)
}

func (r *DebugHeapRecorder) MergeHeapRecord(s *State, label string, record *HeapRecord) *State {
	if sRecord, ok := s.DebugOldHeaps().Get(label).Unpack(); ok {
		if rt.Equal(sRecord, record) {
			return s
		}
		newRecord := sRecord.Copy(record.IntermediateHeaps().PlusPlus(sRecord.IntermediateHeaps()))
		return s.Copy(func(c *StateFields) { c.debugOldHeaps = s.DebugOldHeaps().Updated(label, newRecord) })
	}
	return s.Copy(func(c *StateFields) { c.debugOldHeaps = s.DebugOldHeaps().Updated(label, record) })
}
