// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/SymbExLogger.scala

package silicon

import (
	"encoding/json"
	"fmt"
	"io"
	"math"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"gobra-direct/viper/deps/logging"
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

/**
  * ================================
  * SymbExLogger Usage
  * ================================
  * The SymbExLogger has to be enabled by passing `--ideModeAdvanced` to Silicon.
  * (Passing `--reportStateAfter <n>` enables a lightweight logger that discards all records and only uses them to
  * report what Silicon is currently working on if it makes no progress for n seconds; see [[StateReporter]].)
  * Unless otherwise specified, the default logConfig will be used (viper.silicon.logger.LogConfig.default()):
  * All logged records will be included in the report, but store, heap, and path conditions will be omitted.
  *
  * A custom logConfig can be used by passing `--logConfig <pathToLogConfig>` to Silicon. The logConfig has to be valid
  * JSON in the following format:
  * {
  *   "isBlackList": false,
  *   "includeStore": false,
  *   "includeHeap": false,
  *   "includeOldHeap": false,
  *   "includePcs": false,
  *   "recordConfigs": [
  *     {
  *       "kind": "method"
  *     },
  *     {
  *       "kind": "execute",
  *       "value": "a := 1"
  *     }
  *   ]
  * }
  *
  * isBlackList: specifies whether recordConfigs should be interpreted as a black- or whitelist
  * includeStore: specifies whether store information for each record (that offers it) should be included
  * includeHeap: specifies whether heap information for each record (that offers it) should be included
  * includeOldHeap: specifies whether old heap information for each record (that offers it) should be included
  * includePcs: specifies whether path condition information for each record (that offers it) should be included
  * recordConfigs: array of recordConfig
  * recordConfig.kind: string with which each SymbolicRecord.toTypeString() is matched against
  * recordConfig.value: optional string with which each SymbolicRecord.toSimpleString() is matched against
  *
  * Therefore, the above example leads to the following logger behavior:
  * - No store, heap, old heap, and path condition information will be present in the report
  * - By interpreting recordConfigs as whitelist, all records of type MethodRecord will be included in the report as
  *   well as any ExecuteRecord with statement "a := 1" (all other ExecuteRecords will be omitted)
  */

/**
 * ================================
 * SymbExLogger Architecture
 * ================================
 * Overall concept:
 * 1) [[SymbExLogger]]:
 *    SymbExLogger is the root log for a verification run. Implementers of SymbExLogger define how to make a
 *    [[MemberSymbExLogger]]: the log for a method/function/predicate (member). Contains a map of members logs.
 *    The default implementation is [[NoopSymbExLog]], which ignores all log records. When the symbolic execution logger
 *    is enabled, [[SymbExLog]] is used instead. It instantiates the member loggers as MemberSymbExLog, which records
 *    all log records in memory.
 *    [[viper.silicon.verifier.MainVerifier]] owns the root SymbExLogger, from which member logs can be created.
 * 2) [[MemberSymbExLogger]]:
 *    Handles the log for a member. Most important methods: openScope/closeScope/insertBranchPoint. To 'start'
 *    a record use openScope, to finish the recording use closeScope. For each execution path, there should be a
 *    closeScope for each openScope. Due to branching this means that there might be multiple closeScopes for a
 *    openScope, because the scope has to be closed on each branch. However to support verification failures, the log
 *    does not have to be complete. In case of a missing close scope record, the scope will be closed immediately
 *    before an outer close scope record.
 *    The default implementation is [[NoopMemberSymbExLog]], which ignores all log records. When the symbolic execution
 *    logger is enabled, [[MemberSymbExLog]] is used instead, which records all log records in memory.
 *    Each [[viper.silicon.verifier.Verifier]] owns a [[MemberSymbExLog]] for the member it is currently verifying.
 *    [[viper.silicon.verifier.DefaultMainVerifier]] also owns a [[MemberSymbExLog]], since it also verifies members
 *    itself.
 * 3) Records:
 *    There are scoping records representing open and close scope in the log. These records will be automatically
 *    inserted in the log by SymbExLogger depending on other records.
 *    Structural records represent branching and joining in the resulting log. JoiningRecords are inserted as regular
 *    data records, BranchingRecords are inserted using the special interface (insertBranchPoint, markReachable,
 *    switchToNextBranch, and endBranchPoint).
 *    Data records represent symbolic primitives (execute, evalute, consume, produce) as well as executions of some
 *    algorithms of the symbolic execution engine. Inserting a data record automatically creates a scope for it. Each
 *    subsequent log entry is assumped to be in the scope until scopeClose is invoked.
 *
 *    Example to illustrate the way a silver program is logged:
 *    Assume the following silver code:
 *
 *    method m() {
 *      var a: Int
 *      a := 1
 *      a := a+2
 *    }
 *
 *    This results in a log that can be visualized as a
 *    simple tree (see: SimpleTreeRenderer) as follows:
 *
 *    method m
 *      WellformednessCheck null
 *      execute var a: Int
 *      execute a := 1
 *        evaluate 1
 *      execute a := a + 2
 *        evaluate a + 2
 *          evaluate a
 *          evaluate 2
 *
 *    The order of insert/collapse is as follows:
 *    openScope(method m),
 *    openScope(WellformednessCheck null), closeScope(WellformednessCheck null),
 *    openScope(execute var a), closeScope(execute var a), openScope(execute a := 1), openScope(evaluate 1),
 *    closeScope(evaluate 1), closeScope(execute a := 1),
 *    openScope(execute a := a + 2), openScope(evaluate a + 2), openScope(evaluate a) closeScope(evaluate a),
 *    openScope(evaluate 2), closeScope(evaluate 2), closeScope(evaluate a + 2), closeScope(execute a := a + 2),
 *    closeScope(method m)
 *
 *    CloseScope basically 'removes one indentation', i.e., brings you one level higher in the tree.
 */

/**
  * ================================
  * GUIDE FOR ADDING RECORDS TO SymbExLogger
  * ================================
  *
  * SymbExLogger records calls to several symbolic primitives (execute, evalute, produce, consume) as well as algorithms
  * of Silicon. By default, only the current state, context and parameters of the primitives are stored (if configured
  * in logConfig).
  * If you want to get more information from certain structures, there are several ways to store additional
  * info:
  *
  * 1) Store the information as a CommentRecord.
  * 2) Implement a customized record.
  *
  * Use of CommentRecord (1):
  * At the point in the code where you want to add the comment, call
  * //val id = symbExLog.openScope(new CommentRecord(my_info, σ, c)
  * //symbExLog.closeScope(id)
  * σ is the current state (AnyRef, but should be of type State[_,_,_] usually), my_info
  * is a string that contains the information you want to store, c is the current
  * context. If you want to store more information than just a string, consider (2).
  *
  * Use of custom Records (2):
  * For already existing examples of data records, have look at records/data. In particular ProverAssertRecord might be
  * of interested, because it shows how additional info can be stored and inserted into RecordData during report
  * creation.
  * Inserting new structure records might be a bit more involved, depending on the use case.
  * As an example, the joining (e.g. occurring in pure conditional expressions) is discussed next:
  * Silicon uses Joiner to join execution after an execution block. A JoiningRecord is created at the beginning of the
  * Joiner and added to the log by calling:
  * // val uidJoin = symbExLog.openScope(joiningRecord)
  * After executing the block and joining the execution, the following call to the SymbExLogger is made to close the
  * join scope:
  * // symbExLog.closeScope(uidJoin)
  * Although JoiningRecord is a structural record and joining in symbolic execution has significant impact on the
  * execution structure, JoiningRecord behalves almost as a data record in SymbExLogger:
  * Due to the design that each data record (and joining record) causes a scope and the scope contains all
  * subexpressions, it naturally follows that branching records and their branches inside a join scope will be joined
  * because they are part of join's scope and the scope eventually ends.
  * Hence, of more interest is branching (which most likely occurs in every join scope):
  * If the execution is branched (occurs in Brancher as well as in Executor when following more than one branch) the
  * logger has to be informed about it in order that records on the individual branches are correctly logged.
  * To do so, the following call creates a new branch point with a number of branches that result out of it (but aren't
  * necessarily all reachable):
  * // val uidBranchPoint = symbExLog.insertBranchPoint(2, Some(condition))
  * All records that will subsequently be inserted will be assigned to the first branch.
  * As soon as the execution of the first branch is complete, the logger needs to switch to the next branch:
  * // symbExLog.switchToNextBranch(uidBranchPoint)
  * When the execution of all branches is done, the branch point is concluded:
  * // symbExLog.endBranchPoint(uidBranchPoint)
  * Because the existence as well as non-existence of records on a branch does not imply reachability, the logger
  * needs to be explicitly informed for each branch that is reachable:
  * // symbExLog.markReachable(uidBranchPoint)
  */

// SymbExLogger is the root log of a verification run.
type SymbExLogger[Log MemberSymbExLogger] interface {
	Is_SymbExLogger()
	Members() rt.Map[silver.Member, Log]
	SetMembers(v rt.Map[silver.Member, Log])
	Closed() bool
	SetClosed(v bool)
	IsClosed() bool
	UidCounter() *atomic.Int64
	NewEntityLogger(member silver.Member, pcs PathConditionStack) Log
	FreshUid() int
	WhenEnabled(f func())
	Logs() []Log
	OpenMemberScope(member silver.Member, pcs PathConditionStack) Log
	Close()
}

// SymbExLoggerBase holds the implementation shared by all SymbExLogger implementations.
type SymbExLoggerBase[Log MemberSymbExLogger] struct {
	mu         sync.Mutex
	members    rt.Map[silver.Member, Log] // Collection of logged Method/Predicates/Functions.
	closed     bool
	uidCounter atomic.Int64
	newEntity  func(member silver.Member, pcs PathConditionStack) Log // the overriding newEntityLogger
}

func newSymbExLoggerBase[Log MemberSymbExLogger](newEntity func(silver.Member, PathConditionStack) Log) SymbExLoggerBase[Log] {
	return SymbExLoggerBase[Log]{members: rt.EmptyMap[silver.Member, Log](), newEntity: newEntity}
}

func (*SymbExLoggerBase[Log]) Is_SymbExLogger() {}

// Members is the protected var members.
func (b *SymbExLoggerBase[Log]) Members() rt.Map[silver.Member, Log] { return b.members }
func (b *SymbExLoggerBase[Log]) SetMembers(v rt.Map[silver.Member, Log]) {
	b.members = v
}

// Closed is the protected var closed.
func (b *SymbExLoggerBase[Log]) Closed() bool     { return b.closed }
func (b *SymbExLoggerBase[Log]) SetClosed(v bool) { b.closed = v }

func (b *SymbExLoggerBase[Log]) IsClosed() bool { return b.closed }

// UidCounter is the protected val uidCounter.
func (b *SymbExLoggerBase[Log]) UidCounter() *atomic.Int64 { return &b.uidCounter }

// NewEntityLogger is the protected def newEntityLogger.
func (b *SymbExLoggerBase[Log]) NewEntityLogger(member silver.Member, pcs PathConditionStack) Log {
	return b.newEntity(member, pcs)
}

// FreshUid is uidCounter.getAndIncrement().
func (b *SymbExLoggerBase[Log]) FreshUid() int { return int(b.uidCounter.Add(1) - 1) }

func (b *SymbExLoggerBase[Log]) WhenEnabled(f func()) { f() }

func (b *SymbExLoggerBase[Log]) Logs() []Log { return b.members.Values() }

// Add a new log for a method, function or predicate (member).
//
// @param member Either a MethodRecord, PredicateRecord or a FunctionRecord.
// @param pcs    Current path conditions.
func (b *SymbExLoggerBase[Log]) OpenMemberScope(member silver.Member, pcs PathConditionStack) Log {
	log := b.newEntity(member, pcs)

	func() {
		b.mu.Lock()
		defer b.mu.Unlock()
		if b.IsClosed() {
			// If we time out and close the log, but somehow manage to race to move on to a new member in time, the log is
			// closed so the records are not vacuously recorded, and the log is not added to the map of logs.
			log.Close()
		} else {
			b.members = b.members.Updated(member, log)
		}
	}()

	log.OpenMemberScope()
	return log
}

func (b *SymbExLoggerBase[Log]) Close() {
	b.mu.Lock()
	defer b.mu.Unlock()
	for _, l := range b.members.Values() {
		l.Close()
	}
}

// SymbExLoggerObjT is the companion object of SymbExLogger.
type SymbExLoggerObjT struct{ _ byte }

var SymbExLoggerObj = &SymbExLoggerObjT{}

func (*SymbExLoggerObjT) ProductPrefix() string  { return "SymbExLogger" }
func (*SymbExLoggerObjT) ProductElements() []any { return nil }

// OfConfig creates the logger configured by config (default NoopReporter).
func (o *SymbExLoggerObjT) OfConfig(config *Config) SymbExLogger[MemberSymbExLogger] {
	return o.OfConfig2(config, silver.NoopReporter)
}

// OfConfig2 creates the logger configured by config, reporting state messages to reporter.
func (o *SymbExLoggerObjT) OfConfig2(config *Config, reporter silver.Reporter) SymbExLogger[MemberSymbExLogger] {
	/* Non-positive values are rejected by the config's validation; they are filtered here since the config might
	 * still be used if validation failed (e.g. by the test suite, which passes a dummy input file) */
	var stateReporter rt.Option[*StateReporter] = rt.None[*StateReporter]()
	if rsa, ok := config.ReportStateAfter().ToOption().Unpack(); ok && rsa > 0 {
		seconds := rsa
		stateReporter = rt.Some(NewStateReporter(reporter, int64(seconds)*1000))
	}

	if config.IdeModeAdvanced().Apply() {
		return NewSymbExLog(o.parseLogConfig(config), stateReporter)
	}
	if sr, ok := stateReporter.Unpack(); ok {
		return NewStateReportingSymbExLog(sr)
	}
	return NoopSymbExLog
}

var symbExLoggerTextLogger = logging.GetLogger("viper.silicon.logger.SymbExLogger")

// parseLogConfig reads and parses the --logConfig JSON file, falling back to LogConfig.default().
func (o *SymbExLoggerObjT) parseLogConfig(config *Config) *LogConfig {
	logConfigPath, hasPath := config.LogConfig().ToOption().Unpack()
	if !hasPath {
		return LogConfigObj.Default()
	}
	convertedConfig, err := rt.Try(func() *LogConfig {
		fileContent := strings.Join(rt.LinesIterator(rt.NewPath(logConfigPath).ReadString()), "")
		jsonAst := symbExLoggerParseJson(fileContent)
		_, read := LogConfigProtocol.LogConfigFormat()
		return read(jsonAst)
	})
	if err != nil {
		message := err.Error()
		if e, ok := err.(interface{ GetMessage() string }); ok {
			message = e.GetMessage()
		}
		symbExLoggerTextLogger.Warn(
			fmt.Sprintf("Could not parse the configuration for the symbolic execution logger at %s: ", logConfigPath) +
				fmt.Sprintf("%s The default configuration will be used instead.", message))
		return LogConfigObj.Default()
	}
	return convertedConfig
}

// symbExLoggerParseJson is content.parseJson: exactly one JSON value.
func symbExLoggerParseJson(content string) any {
	decoder := json.NewDecoder(strings.NewReader(content))
	decoder.UseNumber()
	var value any
	if err := decoder.Decode(&value); err != nil {
		panic(rt.NewRuntimeException(err.Error()))
	}
	if _, err := decoder.Token(); err != io.EOF {
		panic(rt.NewRuntimeException("unexpected input after the JSON value"))
	}
	return value
}

// MemberSymbExLogger is the trait of the log of a single member.
type MemberSymbExLogger interface {
	Is_MemberSymbExLogger()
	Member() silver.Member
	Pcs() PathConditionStack
	AppendDataRecord(r DataRecord)
	AppendScopingRecord(r ScopingRecord, ignoreBranchingStack bool)
	AppendBranchingRecord(r *BranchingRecord)
	DoSwitchToNextBranch(uidBranchPoint int)
	MarkBranchReachable(uidBranchPoint int)
	DoEndBranchPoint(uidBranchPoint int)
	WhenEnabled(f func())
	IsClosed() bool
	SetClosed(v bool)
	Close()
	WhenOpen(f func())
	Main() MemberRecord
	SetMain(m MemberRecord)
	OpenMemberScope()
	OpenScope(s DataRecord) int
	InsertBranchPoint(possibleBranchesCount int, condition rt.Option[Term], conditionExp rt.Option[silver.Exp]) int
	SwitchToNextBranch(uidBranchPoint int)
	MarkReachable(uidBranchPoint int)
	EndBranchPoint(uidBranchPoint int)
	CloseScope(n int)
	CloseMemberScope()
	SetSMTQuery(query Term)
	DiscardSMTQuery()
	DeltaStatistics(currentStatistics rt.Map[string, string]) rt.Map[string, string]
	Macros() rt.Map[*App, Term]
	AddMacro(m *App, body Term)
}

// MemberSymbExLoggerBase holds the concrete state and behaviour of the MemberSymbExLogger trait.
type MemberSymbExLoggerBase struct {
	rt.SelfHolder
	log            SymbExLogger[MemberSymbExLogger]
	member         silver.Member
	pcs            PathConditionStack
	mu             sync.Mutex
	closed         bool
	lastStatistics rt.Map[string, string] // Most recent output of (get-info :all-statistics) from the underlying prover
	macros_        rt.Map[*App, Term]     // Maps macros to their body
	main           MemberRecord
}

func newMemberSymbExLoggerBase(log SymbExLogger[MemberSymbExLogger], member silver.Member, pcs PathConditionStack) MemberSymbExLoggerBase {
	return MemberSymbExLoggerBase{
		log:            log,
		member:         member,
		pcs:            pcs,
		lastStatistics: rt.EmptyMap[string, string](),
		macros_:        rt.EmptyMap[*App, Term](),
	}
}

func (*MemberSymbExLoggerBase) Is_MemberSymbExLogger() {}

func (b *MemberSymbExLoggerBase) Member() silver.Member   { return b.member }
func (b *MemberSymbExLoggerBase) Pcs() PathConditionStack { return b.pcs }
func (b *MemberSymbExLoggerBase) Main() MemberRecord      { return b.main }
func (b *MemberSymbExLoggerBase) SetMain(m MemberRecord)  { b.main = m }

func (b *MemberSymbExLoggerBase) WhenEnabled(f func()) { b.log.WhenEnabled(f) }

// IsClosed indicates whether this member's close was already closed.
func (b *MemberSymbExLoggerBase) IsClosed() bool   { return b.closed }
func (b *MemberSymbExLoggerBase) SetClosed(v bool) { b.closed = v }

func (b *MemberSymbExLoggerBase) Close() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.closed = true
}

// WhenOpen runs f under the monitor if the log is not closed.
func (b *MemberSymbExLoggerBase) WhenOpen(f func()) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if !b.Self().(MemberSymbExLogger).IsClosed() {
		f()
	}
}

// OpenMemberScope opens the scope of the member (main record).
func (b *MemberSymbExLoggerBase) OpenMemberScope() {
	switch m := b.member.(type) {
	case *silver.Method:
		b.main = NewMethodRecord(m, b.pcs)
	case *silver.Predicate:
		b.main = NewPredicateRecord(m, b.pcs)
	case *silver.Function:
		b.main = NewFunctionRecord(m, b.pcs)
	default:
		panic(rt.NewNotImplementedError("an implementation is missing"))
	}
	self := b.Self().(MemberSymbExLogger)
	self.OpenScope(b.main)
}

// Inserts the record as well as a corresponding open scope record into the log
//
// @param s non-null record
// @return id with which closeScope should be called
func (b *MemberSymbExLoggerBase) OpenScope(s DataRecord) int {
	self := b.Self().(MemberSymbExLogger)
	s.SetId(b.log.FreshUid())
	self.WhenOpen(func() { self.AppendDataRecord(s) })
	b.insert(NewOpenScopeRecord(s), false)
	return s.Id()
}

// Appends a scoping record to the log unless it's referenced data record is ignored
//
// @param s                    non-null scoping record
// @param ignoreBranchingStack true if the record should always be inserted in the root level
// @return id of the scoping record
func (b *MemberSymbExLoggerBase) insert(s ScopingRecord, ignoreBranchingStack bool) int {
	s.SetId(b.log.FreshUid())
	s.SetTimeMs(time.Now().UnixMilli())
	b.Self().(MemberSymbExLogger).WhenOpen(func() { b.Self().(MemberSymbExLogger).AppendScopingRecord(s, ignoreBranchingStack) })
	return s.Id()
}

// Creates and appends a branching record to the log. Branching records do not cause scopes.
// Use `switchToNextBranch` to change from the current to the next branch and `endBranchPoint` to conclude the
// branch point after all branches were visited.
//
// @param possibleBranchesCount number of branches that this branch point has but are not necessarily all reachable
// @param condition             branch condition
// @return id of the branching record
func (b *MemberSymbExLoggerBase) InsertBranchPoint(possibleBranchesCount int, condition rt.Option[Term], conditionExp rt.Option[silver.Exp]) int {
	branchingRecord := NewBranchingRecord(possibleBranchesCount, condition, conditionExp)
	branchingRecord.SetId(b.log.FreshUid())
	b.Self().(MemberSymbExLogger).WhenOpen(func() { b.Self().(MemberSymbExLogger).AppendBranchingRecord(branchingRecord) })
	return branchingRecord.Id()
}

func (b *MemberSymbExLoggerBase) SwitchToNextBranch(uidBranchPoint int) {
	b.Self().(MemberSymbExLogger).WhenEnabled(func() { b.Self().(MemberSymbExLogger).DoSwitchToNextBranch(uidBranchPoint) })
}

// Marks the current branch of a specific branch point as being reachable
//
// @param uidBranchPoint id of the branching record
func (b *MemberSymbExLoggerBase) MarkReachable(uidBranchPoint int) {
	b.Self().(MemberSymbExLogger).WhenEnabled(func() { b.Self().(MemberSymbExLogger).MarkBranchReachable(uidBranchPoint) })
}

func (b *MemberSymbExLoggerBase) EndBranchPoint(uidBranchPoint int) {
	b.Self().(MemberSymbExLogger).WhenEnabled(func() { b.Self().(MemberSymbExLogger).DoEndBranchPoint(uidBranchPoint) })
}

// Ends the scope of a specific data record by inserting a corresponding close scope record into the log
//
// @param n id of the data record
func (b *MemberSymbExLoggerBase) CloseScope(n int) {
	closeRecord := NewCloseScopeRecord(n)
	b.insert(closeRecord, false)
}

// Ends the scope of the member (i.e. main) by inserting a corresponding close scope record into the log
func (b *MemberSymbExLoggerBase) CloseMemberScope() {
	closeRecord := NewCloseScopeRecord(b.main.Id())
	// always insert this close scope record on the root log instead of at the correct place depending on branching stack:
	b.insert(closeRecord, true)
}

// Record the last prover query that failed.
//
// This is used to record failed SMT queries, that ultimately led Silicon
// to a verification failure. Whenever a new SMT query is successful, then
// the currently recorded one is supposed to be discarded (via the
// discardSMTQuery method), because it did not cause a failure.
//
// @param query The query to be recorded.
func (b *MemberSymbExLoggerBase) SetSMTQuery(query Term) {
	if b.main != nil {
		b.main.SetLastFailedProverQuery(rt.Some(query))
	}
}

// Discard the currently recorded SMT query.
//
// This is supposed to be called when we know the recorded SMT query cannot
// have been the reason for a verification failure (e.g. a new query has
// been performed afterwards).
func (b *MemberSymbExLoggerBase) DiscardSMTQuery() {
	if b.main != nil {
		b.main.SetLastFailedProverQuery(rt.None[Term]())
	}
}

// Calculates the diff between the current and last statistics query.
// The difference is calculated if value can be converted to an int or double
//
// @return map with the current statistics, and the differences (only containing values that could be converted)
//         and keys with appended "-delta"
func (b *MemberSymbExLoggerBase) DeltaStatistics(currentStatistics rt.Map[string, string]) rt.Map[string, string] {
	deltaStatistics := rt.EmptyMap[string, string]()
	for _, pair := range currentStatistics.Entries() {
		delta := b.getDelta(pair)
		if value, ok := delta.F2.Unpack(); ok {
			deltaStatistics = deltaStatistics.Updated(delta.F1+"-delta", value)
		}
	}
	b.Self().(MemberSymbExLogger).WhenEnabled(func() { b.lastStatistics = b.lastStatistics.PlusPlus(currentStatistics) })
	return currentStatistics.PlusPlus(deltaStatistics)
}

func (b *MemberSymbExLoggerBase) getDelta(pair rt.Tuple2[string, string]) rt.Tuple2[string, rt.Option[string]] {
	if last, ok := b.lastStatistics.Lookup(pair.F1); ok {
		if current, ok := symbExLoggerToInt(pair.F2); ok {
			if previous, ok := symbExLoggerToInt(last); ok {
				return rt.T2(pair.F1, rt.Some(strconv.Itoa(int(current-previous))))
			}
		}
		if current, ok := symbExLoggerToDouble(pair.F2); ok {
			if previous, ok := symbExLoggerToDouble(last); ok {
				return rt.T2(pair.F1, rt.Some(symbExLoggerDoubleString(current-previous)))
			}
		}
	}
	return rt.T2(pair.F1, rt.None[string]())
}

// symbExLoggerToInt is Try(s.toInt).toOption.
func symbExLoggerToInt(s string) (int32, bool) {
	i, err := strconv.ParseInt(s, 10, 32)
	return int32(i), err == nil
}

// symbExLoggerToDouble is Try(s.toDouble).toOption.
func symbExLoggerToDouble(s string) (float64, bool) {
	s = configJavaTrim(s)
	if !configFloatSyntax.MatchString(s) {
		return 0, false
	}
	if strings.HasSuffix(s, "NaN") {
		return math.NaN(), true
	}
	if !strings.HasSuffix(s, "Infinity") {
		s = strings.TrimRight(s, "fFdD") // the syntax allows at most one type suffix
	}
	d, _ := strconv.ParseFloat(s, 64) // out of range is 0 or an infinity, as in Java
	return d, true
}

// symbExLoggerDoubleString is Double.toString.
func symbExLoggerDoubleString(d float64) string {
	switch abs := math.Abs(d); {
	case math.IsNaN(d):
		return "NaN"
	case math.IsInf(d, 1):
		return "Infinity"
	case math.IsInf(d, -1):
		return "-Infinity"
	case d == 0 || 1e-3 <= abs && abs < 1e7:
		s := strconv.FormatFloat(d, 'f', -1, 64)
		if !strings.Contains(s, ".") {
			s += ".0"
		}
		return s
	}
	mantissa, exponent, _ := strings.Cut(strconv.FormatFloat(d, 'e', -1, 64), "e")
	if !strings.Contains(mantissa, ".") {
		mantissa += ".0"
	}
	e, _ := strconv.Atoi(exponent)
	return mantissa + "E" + strconv.Itoa(e)
}

func (b *MemberSymbExLoggerBase) Macros() rt.Map[*App, Term] { return b.macros_ }

func (b *MemberSymbExLoggerBase) AddMacro(m *App, body Term) {
	b.Self().(MemberSymbExLogger).WhenEnabled(func() { b.macros_ = b.macros_.Updated(m, body) })
}

// NoopSymbExLogT is the case object NoopSymbExLog.
type NoopSymbExLogT struct {
	SymbExLoggerBase[MemberSymbExLogger]
}

var NoopSymbExLog = newNoopSymbExLog()

func newNoopSymbExLog() *NoopSymbExLogT {
	x := &NoopSymbExLogT{}
	x.SymbExLoggerBase = newSymbExLoggerBase[MemberSymbExLogger](func(silver.Member, PathConditionStack) MemberSymbExLogger {
		return NoopMemberSymbExLog
	})
	return x
}

func (*NoopSymbExLogT) WhenEnabled(f func()) {}

func (x *NoopSymbExLogT) OpenMemberScope(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
	return NoopMemberSymbExLog
}

func (*NoopSymbExLogT) ProductPrefix() string  { return "NoopSymbExLog" }
func (*NoopSymbExLogT) ProductElements() []any { return nil }

// SymbExLog is the root logger that keeps all records in memory.
type SymbExLog struct {
	SymbExLoggerBase[MemberSymbExLogger]
	logConfig     *LogConfig
	stateReporter rt.Option[*StateReporter]
}

// NewSymbExLog constructs a SymbExLog.
func NewSymbExLog(logConfig *LogConfig, stateReporter rt.Option[*StateReporter]) *SymbExLog {
	x := &SymbExLog{logConfig: logConfig, stateReporter: stateReporter}
	x.SymbExLoggerBase = newSymbExLoggerBase[MemberSymbExLogger](func(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
		return x.newEntityLogger(member, pcs)
	})
	return x
}

func (x *SymbExLog) LogConfig() *LogConfig { return x.logConfig }
func (x *SymbExLog) StateReporter() rt.Option[*StateReporter] {
	return x.stateReporter
}

func (x *SymbExLog) NewEntityLogger(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
	return x.newEntityLogger(member, pcs)
}

func (x *SymbExLog) newEntityLogger(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
	if sr, ok := x.stateReporter.Unpack(); ok {
		log := NewMemberSymbExLog(x, x.logConfig, member, pcs)
		log.SetStateReporter(sr)
		sr.Register(log)
		return log
	}
	return NewMemberSymbExLog(x, x.logConfig, member, pcs)
}

func (x *SymbExLog) Close() {
	x.SymbExLoggerBase.Close()
	if sr, ok := x.stateReporter.Unpack(); ok {
		sr.Close()
	}
}

func (*SymbExLog) ProductPrefix() string { return "SymbExLog" }
func (x *SymbExLog) ProductElements() []any {
	return []any{x.logConfig, x.stateReporter}
}

// ToSimpleTreeString is a simple string representation of the logs.
func (x *SymbExLog) ToSimpleTreeString() string {
	simpleTreeRenderer := NewSimpleTreeRenderer()
	logs := rt.Map1(x.Members().Values(), func(l MemberSymbExLogger) *MemberSymbExLog { return l.(*MemberSymbExLog) })
	return simpleTreeRenderer.Render(logs)
}

// Root log that only keeps track of Silicon's current state in order to report it if Silicon does not make
// progress for too long (see [[StateReporter]]); the records themselves are discarded.
type StateReportingSymbExLog struct {
	SymbExLoggerBase[MemberSymbExLogger]
	stateReporter *StateReporter
}

// NewStateReportingSymbExLog constructs a StateReportingSymbExLog.
func NewStateReportingSymbExLog(stateReporter *StateReporter) *StateReportingSymbExLog {
	x := &StateReportingSymbExLog{stateReporter: stateReporter}
	x.SymbExLoggerBase = newSymbExLoggerBase[MemberSymbExLogger](func(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
		return x.newEntityLogger(member, pcs)
	})
	return x
}

func (x *StateReportingSymbExLog) NewEntityLogger(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
	return x.newEntityLogger(member, pcs)
}

func (x *StateReportingSymbExLog) newEntityLogger(member silver.Member, pcs PathConditionStack) MemberSymbExLogger {
	sr := x.stateReporter
	log := NewDiscardingMemberSymbExLog(x, member, pcs)
	log.SetStateReporter(sr)
	sr.Register(log)
	return log
}

func (x *StateReportingSymbExLog) Close() {
	x.SymbExLoggerBase.Close()
	x.stateReporter.Close()
}

// A member log that discards all records. In contrast to [[NoopMemberSymbExLog]], it still assigns ids to records
// and invokes the record hooks, which makes it a suitable base for mixins such as
// [[StateReportingMemberSymbExLogger]].
type DiscardingMemberSymbExLog struct {
	MemberSymbExLoggerBase
	srBase *StateReportingMemberSymbExLoggerBase
}

// NewDiscardingMemberSymbExLog constructs a DiscardingMemberSymbExLog.
func NewDiscardingMemberSymbExLog(log SymbExLogger[MemberSymbExLogger], member silver.Member, pcs PathConditionStack) *DiscardingMemberSymbExLog {
	x := &DiscardingMemberSymbExLog{MemberSymbExLoggerBase: newMemberSymbExLoggerBase(log, member, pcs)}
	x.InitSelf(x)
	return x
}

func (x *DiscardingMemberSymbExLog) SetStateReporter(sr *StateReporter) {
	x.srBase = newStateReportingMemberSymbExLoggerBase(sr)
}

func (x *DiscardingMemberSymbExLog) AppendDataRecord(r DataRecord) {
	if x.srBase != nil {
		x.srBase.StateReporting_AppendDataRecord(r)
	}
}

func (x *DiscardingMemberSymbExLog) AppendScopingRecord(r ScopingRecord, ignoreBranchingStack bool) {
	if x.srBase != nil {
		x.srBase.StateReporting_AppendScopingRecord(x, r)
	}
}
func (x *DiscardingMemberSymbExLog) AppendBranchingRecord(r *BranchingRecord) {
	if x.srBase != nil {
		x.srBase.StateReporting_AppendBranchingRecord(r)
	}
}
func (x *DiscardingMemberSymbExLog) MarkBranchReachable(uidBranchPoint int) {
	if x.srBase != nil {
		x.srBase.StateReporting_MarkBranchReachable()
	}
}
func (x *DiscardingMemberSymbExLog) DoSwitchToNextBranch(uidBranchPoint int) {
	if x.srBase != nil {
		x.srBase.StateReporting_DoSwitchToNextBranch()
	}
}
func (x *DiscardingMemberSymbExLog) DoEndBranchPoint(uidBranchPoint int) {
	if x.srBase != nil {
		x.srBase.StateReporting_DoEndBranchPoint()
	}
}
func (x *DiscardingMemberSymbExLog) Close() {
	x.MemberSymbExLoggerBase.Close()
	if x.srBase != nil {
		x.srBase.StateReporting_Close(x)
	}
}
func (x *DiscardingMemberSymbExLog) Is_StateReportingMemberSymbExLogger() {}
func (x *DiscardingMemberSymbExLog) StateReporter() *StateReporter {
	if x.srBase == nil {
		return nil
	}
	return x.srBase.StateReporter()
}
func (x *DiscardingMemberSymbExLog) ReportStateIfStalled(now int64) {
	if x.srBase != nil {
		x.srBase.ReportState(x, now)
	}
}

// NoopMemberSymbExLogT is the case object NoopMemberSymbExLog.
type NoopMemberSymbExLogT struct {
	MemberSymbExLoggerBase
}

var NoopMemberSymbExLog = newNoopMemberSymbExLog()

func newNoopMemberSymbExLog() *NoopMemberSymbExLogT {
	x := &NoopMemberSymbExLogT{MemberSymbExLoggerBase: newMemberSymbExLoggerBase(nil, nil, nil)}
	x.InitSelf(x)
	return x
}

func (*NoopMemberSymbExLogT) AppendDataRecord(r DataRecord)                                  {}
func (*NoopMemberSymbExLogT) AppendScopingRecord(r ScopingRecord, ignoreBranchingStack bool) {}
func (*NoopMemberSymbExLogT) AppendBranchingRecord(r *BranchingRecord)                       {}
func (*NoopMemberSymbExLogT) MarkBranchReachable(uidBranchPoint int)                         {}
func (*NoopMemberSymbExLogT) DoSwitchToNextBranch(uidBranchPoint int)                        {}
func (*NoopMemberSymbExLogT) DoEndBranchPoint(uidBranchPoint int)                            {}
func (*NoopMemberSymbExLogT) WhenEnabled(f func())                                           {}
func (*NoopMemberSymbExLogT) OpenMemberScope()                                               {}
func (*NoopMemberSymbExLogT) OpenScope(s DataRecord) int                                     { return 0 }
func (*NoopMemberSymbExLogT) InsertBranchPoint(possibleBranchesCount int, condition rt.Option[Term], conditionExp rt.Option[silver.Exp]) int {
	return 0
}
func (*NoopMemberSymbExLogT) MarkReachable(uidBranchPoint int) {}
func (*NoopMemberSymbExLogT) CloseScope(n int)                 {}
func (*NoopMemberSymbExLogT) CloseMemberScope()                {}
func (*NoopMemberSymbExLogT) SetSMTQuery(query Term)           {}
func (*NoopMemberSymbExLogT) DiscardSMTQuery()                 {}
func (*NoopMemberSymbExLogT) ProductPrefix() string            { return "NoopMemberSymbExLog" }
func (*NoopMemberSymbExLogT) ProductElements() []any           { return nil }

// MemberSymbExLog is the member log that records all records in memory.
type MemberSymbExLog struct {
	MemberSymbExLoggerBase
	srBase    *StateReportingMemberSymbExLoggerBase
	logConfig *LogConfig
	// top level log entries for this member; these log entries were recorded consecutively without branching;
	// in case branching occured, one of these records is a BranchingRecord with all branches as field attached to it
	log []SymbolicRecord
	// this stack keeps track of BranchingRecords while adding records to the log; as soon as all branches of a
	// BranchingRecord are done, logging has to switch back to the previous BranchingRecord
	branchingStack []*BranchingRecord
	// if a record was ignored due to the logConfig, its ID is tracked here and corresponding open and close scope
	// records will be ignored too
	ignoredDataRecords rt.Set[int]
}

// NewMemberSymbExLog constructs a MemberSymbExLog.
func NewMemberSymbExLog(rootLog SymbExLogger[MemberSymbExLogger], logConfig *LogConfig, member silver.Member, pcs PathConditionStack) *MemberSymbExLog {
	x := &MemberSymbExLog{
		MemberSymbExLoggerBase: newMemberSymbExLoggerBase(rootLog, member, pcs),
		logConfig:              logConfig,
		log:                    []SymbolicRecord{},
		branchingStack:         []*BranchingRecord{},
		ignoredDataRecords:     rt.EmptySet[int](),
	}
	x.InitSelf(x)
	return x
}

func (x *MemberSymbExLog) SetStateReporter(sr *StateReporter) {
	x.srBase = newStateReportingMemberSymbExLoggerBase(sr)
}

func (x *MemberSymbExLog) Is_StateReportingMemberSymbExLogger() {}
func (x *MemberSymbExLog) StateReporter() *StateReporter {
	if x.srBase == nil {
		return nil
	}
	return x.srBase.StateReporter()
}
func (x *MemberSymbExLog) ReportStateIfStalled(now int64) {
	if x.srBase != nil {
		x.srBase.ReportState(x, now)
	}
}

func (x *MemberSymbExLog) Log() []SymbolicRecord              { return x.log }
func (x *MemberSymbExLog) BranchingStack() []*BranchingRecord { return x.branchingStack }
func (x *MemberSymbExLog) IgnoredDataRecords() rt.Set[int]    { return x.ignoredDataRecords }

func (x *MemberSymbExLog) SetLog(v []SymbolicRecord)              { x.log = v }
func (x *MemberSymbExLog) SetBranchingStack(v []*BranchingRecord) { x.branchingStack = v }
func (x *MemberSymbExLog) SetIgnoredDataRecords(v rt.Set[int])    { x.ignoredDataRecords = v }

func (x *MemberSymbExLog) String() string {
	return NewSimpleTreeRenderer().RenderMember(x)
}

func (x *MemberSymbExLog) AppendRecord(r SymbolicRecord, ignoreBranchingStack bool) {
	if len(x.branchingStack) == 0 || ignoreBranchingStack {
		x.log = rt.Append(x.log, r)
	} else {
		x.branchingStack[0].AppendLog(r)
	}
}

func (x *MemberSymbExLog) AppendDataRecord(r DataRecord) {
	var shouldIgnore bool
	if _, ok := x.logConfig.GetRecordConfig(r).Unpack(); ok {
		shouldIgnore = x.logConfig.IsBlackList()
	} else {
		shouldIgnore = !x.logConfig.IsBlackList()
	}

	if shouldIgnore {
		x.ignoredDataRecords = x.ignoredDataRecords.Plus(r.Id())
	} else {
		x.AppendRecord(r, false)
	}
	if x.srBase != nil {
		x.srBase.StateReporting_AppendDataRecord(r)
	}
}

func (x *MemberSymbExLog) AppendScopingRecord(r ScopingRecord, ignoreBranchingStack bool) {
	if !x.ignoredDataRecords.Contains(r.RefId()) {
		if ignoreBranchingStack {
			x.log = rt.Append[SymbolicRecord](x.log, r)
		} else {
			x.AppendRecord(r, false)
		}
	}
	if x.srBase != nil {
		x.srBase.StateReporting_AppendScopingRecord(x, r)
	}
}

func (x *MemberSymbExLog) AppendBranchingRecord(r *BranchingRecord) {
	x.AppendRecord(r, false)
	x.branchingStack = rt.Prepend(r, x.branchingStack)
	if x.srBase != nil {
		x.srBase.StateReporting_AppendBranchingRecord(r)
	}
}

func (x *MemberSymbExLog) DoSwitchToNextBranch(uidBranchPoint int) {
	rt.Assert(len(x.branchingStack) > 0, nil)
	branchingRecord := x.branchingStack[0]
	rt.Assert(branchingRecord.Id() == uidBranchPoint, nil)
	// no close scope is inserted because branches are not considered scopes
	branchingRecord.SwitchToNextBranch()
	if x.srBase != nil {
		x.srBase.StateReporting_DoSwitchToNextBranch()
	}
}

func (x *MemberSymbExLog) MarkBranchReachable(uidBranchPoint int) {
	rt.Assert(len(x.branchingStack) > 0, nil)
	branchingRecord := x.branchingStack[0]
	rt.Assert(branchingRecord.Id() == uidBranchPoint, nil)
	branchingRecord.MarkReachable()
	if x.srBase != nil {
		x.srBase.StateReporting_MarkBranchReachable()
	}
}

func (x *MemberSymbExLog) DoEndBranchPoint(uidBranchPoint int) {
	rt.Assert(len(x.branchingStack) > 0, nil)
	branchingRecord := x.branchingStack[0]
	rt.Assert(branchingRecord.Id() == uidBranchPoint, nil)
	// no close scope is inserted because branches are not considered scopes
	x.branchingStack = x.branchingStack[1:]
	if x.srBase != nil {
		x.srBase.StateReporting_DoEndBranchPoint()
	}
}

func (x *MemberSymbExLog) Close() {
	x.MemberSymbExLoggerBase.Close()
	if x.srBase != nil {
		x.srBase.StateReporting_Close(x)
	}
}
