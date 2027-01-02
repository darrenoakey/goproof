// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/logger/StateReporting.scala

package silicon

import (
	"fmt"
	"sort"
	"sync"
	"time"

	"gobra-direct/viper/deps/logging"
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

/**
 * ================================
 * State reporting (--reportStateAfter)
 * ================================
 * When Silicon spends a long time on a single proof obligation (typically: waiting for the prover to answer a hard
 * query), users get no feedback about what Silicon is doing. This functionality, which is modelled after the
 * corresponding functionality in VerCors, reports Silicon's current state whenever no new records have been added to a
 * member's symbolic execution log for a configurable amount of time.
 *
 * StateReportingMemberSymbExLogger is a stackable mixin for MemberSymbExLogger implementations that keeps track of the
 * data records whose scopes are currently open, together with the branch conditions of the current execution path.
 * StateReporter is shared by all member logs of a verification run and periodically checks (from a separate daemon
 * thread) whether any of them has not made progress for too long; if so, it reports a VerifierStateMessage describing
 * the open records, once per period without progress.
 */

// StateReporter reports the current state of stalled member logs.
type StateReporter struct {
	mu                 sync.Mutex
	reporter           silver.Reporter
	reportAfterMillis  int64
	pollIntervalMillis int64
	active             []StateReportingMemberSymbExLogger
	executor           rt.Option[chan struct{}]
	closed             bool
}

// NewStateReporter constructs a StateReporter.
func NewStateReporter(reporter silver.Reporter, reportAfterMillis int64) *StateReporter {
	rt.Require(reportAfterMillis > 0, func() string { return "reportAfterMillis must be positive" })
	x := &StateReporter{reporter: reporter, reportAfterMillis: reportAfterMillis}
	x.pollIntervalMillis = min(max(reportAfterMillis/10, 50), 1000)
	return x
}

func (r *StateReporter) Reporter() silver.Reporter { return r.reporter }
func (r *StateReporter) ReportAfterMillis() int64  { return r.reportAfterMillis }

// Register starts monitoring log. The polling goroutine is started lazily when the first log is registered.
func (r *StateReporter) Register(log StateReportingMemberSymbExLogger) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.closed {
		return
	}

	if !rt.Exists(r.active, func(l StateReportingMemberSymbExLogger) bool { return rt.Same(l, log) }) {
		r.active = rt.Append(r.active, log)
	}

	if _, ok := r.executor.Unpack(); !ok {
		stop := make(chan struct{})
		r.executor = rt.Some(stop)
		interval := time.Duration(r.pollIntervalMillis) * time.Millisecond
		go func() {
			// scheduleWithFixedDelay: the delay starts when the previous poll has ended.
			timer := time.NewTimer(interval)
			defer timer.Stop()
			for {
				select {
				case <-stop:
					return
				case <-timer.C:
					r.poll()
					timer.Reset(interval)
				}
			}
		}()
	}
}

// Unregister stops monitoring log. The polling goroutine is stopped when no logs remain.
func (r *StateReporter) Unregister(log StateReportingMemberSymbExLogger) {
	r.mu.Lock()
	defer r.mu.Unlock()
	out := make([]StateReportingMemberSymbExLogger, 0, len(r.active))
	for _, l := range r.active {
		if !rt.Same(l, log) {
			out = append(out, l)
		}
	}
	r.active = out
	if len(r.active) == 0 {
		r.stopExecutor()
	}
}

func (r *StateReporter) Close() {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.closed = true
	r.active = nil
	r.stopExecutor()
}

func (r *StateReporter) stopExecutor() {
	if stop, ok := r.executor.Unpack(); ok {
		close(stop)
	}
	r.executor = rt.None[chan struct{}]()
}

func (r *StateReporter) poll() {
	now := time.Now().UnixMilli()
	r.mu.Lock()
	logs := append([]StateReportingMemberSymbExLogger{}, r.active...)
	r.mu.Unlock()
	for _, log := range logs {
		func(l StateReportingMemberSymbExLogger) {
			defer func() {
				if e := recover(); e != nil {
					stateReporterTextLogger.Warn(fmt.Sprintf("Reporting Silicon's current state failed: %s", rt.Str(rt.AsError(e))))
				}
			}()
			l.ReportStateIfStalled(now)
		}(log)
	}
}

var stateReporterTextLogger = logging.GetLogger("viper.silicon.logger.StateReporter")

// StateReporterObjT is the companion object of StateReporter.
type StateReporterObjT struct{ _ byte }

var StateReporterObj = &StateReporterObjT{}

// Step converts a record into a step of a VerifierState; multi-line descriptions are cut after the first line.
func (*StateReporterObjT) Step(record DataRecord) *silver.VerifierStep {
	text := record.ToSimpleString()
	firstLine := rt.HeadOption(rt.LinesIterator(text)).GetOrElse(func() string { return "" })
	description := firstLine
	if len(firstLine) < len(text) {
		description = firstLine + " ..."
	}
	var node rt.Option[silver.Node] = rt.None[silver.Node]()
	if v := record.Value(); v != nil {
		node = rt.Some(v)
	}
	return silver.NewVerifierStep(record.ToTypeString(), node, description)
}

// TakenBranch is the branch currently being explored at some branch point.
type TakenBranch interface {
	Is_TakenBranch()
	// Next is the next branch of the same branch point.
	Next() TakenBranch
	Condition() silver.BranchCondition
}

// TakenBranchObjT is the companion object of TakenBranch.
type TakenBranchObjT struct{ _ byte }

var TakenBranchObj = &TakenBranchObjT{}

// First is TakenBranch.first(r).
func (*TakenBranchObjT) First(r *BranchingRecord) TakenBranch {
	expOpt, expOk := r.ConditionExp().Unpack()
	termOpt, termOk := r.Condition().Unpack()
	if expOk {
		return NewExp(expOpt)
	}
	if termOk {
		return NewTakenBranch_Term(termOpt)
	}
	return NewAlternative(0, len(r.GetBranchInfos()))
}

// Exp is case class TakenBranch.Exp(exp).
type Exp struct {
	exp silver.Exp
}

func NewExp(exp silver.Exp) *Exp { return &Exp{exp: exp} }
func (*Exp) Is_TakenBranch()                {}
func (x *Exp) Exp() silver.Exp              { return x.exp }
func (x *Exp) Next() TakenBranch {
	if n, ok := x.exp.(*silver.Not); ok {
		return NewExp(n.Exp())
	}
	return NewExp(silver.NewNot(x.exp, x.exp.Pos(), x.exp.Info(), silver.NoTrafos))
}
func (x *Exp) Condition() silver.BranchCondition {
	return silver.NewCondition(x.exp)
}

func (*Exp) ProductPrefix() string     { return "Exp" }
func (x *Exp) ProductElements() []any { return []any{x.exp} }

// TakenBranch_Term is case class TakenBranch.Term(term).
type TakenBranch_Term struct {
	term Term
}

func NewTakenBranch_Term(term Term) *TakenBranch_Term { return &TakenBranch_Term{term: term} }
func (*TakenBranch_Term) Is_TakenBranch()             {}
func (x *TakenBranch_Term) Term() Term                { return x.term }
func (x *TakenBranch_Term) Next() TakenBranch {
	return NewTakenBranch_Term(NotObj.Apply(x.term))
}
func (x *TakenBranch_Term) Condition() silver.BranchCondition {
	return silver.NewOpaqueCondition(rt.Str(x.term))
}

func (*TakenBranch_Term) ProductPrefix() string     { return "Term" }
func (x *TakenBranch_Term) ProductElements() []any { return []any{x.term} }

// Alternative is case class TakenBranch.Alternative(index, count): branch points without a condition, e.g. the successor
// edges of a CFG block.
type Alternative struct {
	index int
	count int
}

func NewAlternative(index int, count int) *Alternative {
	return &Alternative{index: index, count: count}
}
func (*Alternative) Is_TakenBranch() {}
func (x *Alternative) Index() int    { return x.index }
func (x *Alternative) Count() int    { return x.count }
func (x *Alternative) Next() TakenBranch {
	return NewAlternative(x.index+1, x.count)
}
func (x *Alternative) Condition() silver.BranchCondition {
	return silver.NewAlternative(x.index, x.count)
}

func (*Alternative) ProductPrefix() string     { return "Alternative" }
func (x *Alternative) ProductElements() []any { return []any{x.index, x.count} }

// StateReportingMemberSymbExLogger is the stackable mixin for MemberSymbExLogger implementations, see StateReporter.
//
// Must be mixed into a class that implements the abstract record hooks of MemberSymbExLogger, e.g. MemberSymbExLog or
// DiscardingMemberSymbExLog, and must be registered with the StateReporter after construction.
type StateReportingMemberSymbExLogger interface {
	MemberSymbExLogger
	Is_StateReportingMemberSymbExLogger()
	StateReporter() *StateReporter
	ReportStateIfStalled(now int64)
}

// StateReportingMemberSymbExLoggerBase holds the state of the StateReportingMemberSymbExLogger mixin.
type StateReportingMemberSymbExLoggerBase struct {
	stateReporter *StateReporter
	lock          sync.Mutex

	/* All of the following fields are guarded by `lock`. */

	// openScopeFrames: records whose scope is currently open, per branch point: the head frame belongs to the
	// innermost branch point, the last frame is the member's root frame.
	openScopeFrames [][]*linkedMapEntry
	// closedWithinCurrentBranch: for each branch point, the records opened in an enclosing frame whose scope was
	// closed while exploring the current branch (since scopes are closed on every branch, such records are still
	// "open" from the perspective of the enclosing frame, but not on the current execution path).
	closedWithinCurrentBranch []map[int]bool
	// closedWithinAnyBranch: like closedWithinCurrentBranch, but accumulated over all branches of each branch point.
	closedWithinAnyBranch []map[int]bool
	// takenBranches: branches taken on the current execution path, innermost first.
	takenBranches             []TakenBranch
	lastProgressMillis        int64
	reportedSinceLastProgress bool
	finished                  bool
}

type linkedMapEntry struct {
	id     int
	record DataRecord
}

func newStateReportingMemberSymbExLoggerBase(sr *StateReporter) *StateReportingMemberSymbExLoggerBase {
	return &StateReportingMemberSymbExLoggerBase{
		stateReporter:             sr,
		openScopeFrames:           [][]*linkedMapEntry{{}},
		closedWithinCurrentBranch: []map[int]bool{{}},
		closedWithinAnyBranch:     []map[int]bool{{}},
		takenBranches:             []TakenBranch{},
		lastProgressMillis:        time.Now().UnixMilli(),
	}
}

func (s *StateReportingMemberSymbExLoggerBase) StateReporter() *StateReporter { return s.stateReporter }

func (*StateReportingMemberSymbExLoggerBase) Is_StateReportingMemberSymbExLogger() {}

// StateReporting_AppendDataRecord is the mixin's abstract override of appendDataRecord.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_AppendDataRecord(r DataRecord) {
	s.lock.Lock()
	defer s.lock.Unlock()
	s.openScopeFrames[0] = setLinkedMap(s.openScopeFrames[0], r.Id(), r)
	s.progressed()
}

// StateReporting_AppendScopingRecord is the mixin's abstract override of appendScopingRecord.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_AppendScopingRecord(self StateReportingMemberSymbExLogger, r ScopingRecord) {
	switch rec := r.(type) {
	case *CloseScopeRecord:
		isMemberClose := func() bool {
			s.lock.Lock()
			defer s.lock.Unlock()
			frame := s.openScopeFrames[0]
			found := -1
			for i, e := range frame {
				if e.id == rec.RefId() {
					found = i
					break
				}
			}
			if found >= 0 {
				s.openScopeFrames[0] = rt.Concat(frame[:found], frame[found+1:])
			} else {
				s.closedWithinCurrentBranch[0][rec.RefId()] = true
				s.closedWithinAnyBranch[0][rec.RefId()] = true
			}
			s.progressed()
			return self.Main() != nil && rec.RefId() == self.Main().Id()
		}()
		if isMemberClose {
			s.StateReporting_Finish(self)
		}
	case *OpenScopeRecord:
		/* Already accounted for by appendDataRecord */
	default:
		panic(rt.NewMatchError(r))
	}
}

// StateReporting_AppendBranchingRecord is the mixin's abstract override of appendBranchingRecord.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_AppendBranchingRecord(r *BranchingRecord) {
	s.lock.Lock()
	defer s.lock.Unlock()
	s.openScopeFrames = append([][]*linkedMapEntry{{}}, s.openScopeFrames...)
	s.closedWithinCurrentBranch = append([]map[int]bool{{}}, s.closedWithinCurrentBranch...)
	s.closedWithinAnyBranch = append([]map[int]bool{{}}, s.closedWithinAnyBranch...)
	s.takenBranches = append([]TakenBranch{TakenBranchObj.First(r)}, s.takenBranches...)
	s.progressed()
}

// StateReporting_DoSwitchToNextBranch is the mixin's abstract override of doSwitchToNextBranch.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_DoSwitchToNextBranch() {
	s.lock.Lock()
	defer s.lock.Unlock()
	s.openScopeFrames[0] = []*linkedMapEntry{}
	s.closedWithinCurrentBranch[0] = map[int]bool{}
	s.takenBranches = append([]TakenBranch{s.takenBranches[0].Next()}, s.takenBranches[1:]...)
	s.progressed()
}

// StateReporting_MarkBranchReachable is the mixin's abstract override of markBranchReachable.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_MarkBranchReachable() {
	s.lock.Lock()
	defer s.lock.Unlock()
	s.progressed()
}

// StateReporting_DoEndBranchPoint is the mixin's abstract override of doEndBranchPoint.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_DoEndBranchPoint() {
	s.lock.Lock()
	defer s.lock.Unlock()
	s.openScopeFrames = s.openScopeFrames[1:]
	// Scopes that were closed on some branch are closed for good once all branches have been explored
	for id := range s.closedWithinAnyBranch[0] {
		for fi := range s.openScopeFrames {
			frame := s.openScopeFrames[fi]
			out := make([]*linkedMapEntry, 0, len(frame))
			for _, e := range frame {
				if e.id != id {
					out = append(out, e)
				}
			}
			s.openScopeFrames[fi] = out
		}
	}
	s.closedWithinCurrentBranch = s.closedWithinCurrentBranch[1:]
	s.closedWithinAnyBranch = s.closedWithinAnyBranch[1:]
	s.takenBranches = s.takenBranches[1:]
	s.progressed()
}

// StateReporting_Close is the mixin's override of close.
func (s *StateReportingMemberSymbExLoggerBase) StateReporting_Close(self StateReportingMemberSymbExLogger) {
	s.StateReporting_Finish(self)
}

func (s *StateReportingMemberSymbExLoggerBase) progressed() {
	s.lastProgressMillis = time.Now().UnixMilli()
	s.reportedSinceLastProgress = false
}

func (s *StateReportingMemberSymbExLoggerBase) StateReporting_Finish(self StateReportingMemberSymbExLogger) {
	s.lock.Lock()
	s.finished = true
	s.lock.Unlock()
	s.stateReporter.Unregister(self)
}

// ReportState is the mixin's reportStateIfStalled; it is invoked periodically by the StateReporter.
func (s *StateReportingMemberSymbExLoggerBase) ReportState(self StateReportingMemberSymbExLogger, now int64) {
	message := func() rt.Option[*silver.VerifierStateMessage] {
		s.lock.Lock()
		defer s.lock.Unlock()
		stalledFor := now - s.lastProgressMillis

		if s.finished || s.reportedSinceLastProgress || stalledFor < s.stateReporter.ReportAfterMillis() {
			return rt.None[*silver.VerifierStateMessage]()
		}
		s.reportedSinceLastProgress = true
		return rt.Some(silver.NewVerifierStateMessage(SiliconObj.Name(), self.Member(), stalledFor, s.currentState()))
	}()

	if msg, ok := message.Unpack(); ok {
		s.stateReporter.Reporter().Report(msg)
	}
}

// currentState returns the currently open records as a VerifierState, outermost frame first.
// Must be called while holding lock.
func (s *StateReportingMemberSymbExLoggerBase) currentState() *silver.VerifierState {
	notOnCurrentPath := map[int]bool{}
	for _, m := range s.closedWithinCurrentBranch {
		for id := range m {
			notOnCurrentPath[id] = true
		}
	}
	frames := make([][]*linkedMapEntry, 0, len(s.openScopeFrames))
	for i := len(s.openScopeFrames) - 1; i >= 0; i-- {
		frames = append(frames, s.openScopeFrames[i])
	}
	conditions := make([]rt.Option[silver.BranchCondition], 0, len(s.takenBranches)+1)
	conditions = append(conditions, rt.None[silver.BranchCondition]())
	for i := len(s.takenBranches) - 1; i >= 0; i-- {
		conditions = append(conditions, rt.Some(s.takenBranches[i].Condition()))
	}
	stateFrames := make([]*silver.VerifierStateFrame, 0, len(frames))
	for _, fc := range rt.Zip(frames, conditions) {
		frame, condition := fc.F1, fc.F2
		records := make([]*linkedMapEntry, len(frame))
		copy(records, frame)
		sort.SliceStable(records, func(a, b int) bool { return records[a].id < records[b].id })
		steps := make([]*silver.VerifierStep, 0, len(records))
		for _, e := range records {
			if notOnCurrentPath[e.id] {
				continue
			}
			steps = append(steps, StateReporterObj.Step(e.record))
		}
		stateFrames = append(stateFrames, silver.NewVerifierStateFrame(condition, steps))
	}
	return silver.NewVerifierState(stateFrames)
}

// setLinkedMap is the mutable.LinkedHashMap update `map(id) = r`.
func setLinkedMap(frame []*linkedMapEntry, id int, r DataRecord) []*linkedMapEntry {
	for _, e := range frame {
		if e.id == id {
			e.record = r
			return frame
		}
	}
	return append(frame, &linkedMapEntry{id: id, record: r})
}
