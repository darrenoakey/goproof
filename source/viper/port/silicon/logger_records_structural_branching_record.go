// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/structural/BranchingRecord.scala

package silicon

import (
	"time"
 "fmt"
 "slices"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// BranchingRecord is a structural record for a branch point.
type BranchingRecord struct {
	structuralRecordBase
	symbolicRecordBase
	condition          rt.Option[Term]
	conditionExp       rt.Option[silver.Exp]
	currentBranchIndex int
	branches           []*BranchInfo
	toSimpleStr        rt.Lazy[string]
}

// NewBranchingRecord constructs a BranchingRecord with possibleBranchesCount branches.
func NewBranchingRecord(possibleBranchesCount int, condition rt.Option[Term], conditionExp rt.Option[silver.Exp]) *BranchingRecord {
	x := &BranchingRecord{condition: condition, conditionExp: conditionExp}
	x.InitSymbolicRecordBase(x)
	x.branches = make([]*BranchInfo, max(0, int(int32(possibleBranchesCount))))
	for i := range x.branches {
		x.branches[i] = NewBranchInfo()
	}
	return x
}

func (*BranchingRecord) Is_StructuralRecord()                  {}
func (x *BranchingRecord) Condition() rt.Option[Term]          { return x.condition }
func (x *BranchingRecord) ConditionExp() rt.Option[silver.Exp] { return x.conditionExp }

func (x *BranchingRecord) GetCurrentBranch() *BranchInfo {
	rt.Assert(0 <= x.currentBranchIndex && x.currentBranchIndex < len(x.branches), nil)
	return x.branches[x.currentBranchIndex]
}

func (x *BranchingRecord) AppendLog(r SymbolicRecord) {
	branch := x.GetCurrentBranch()
 branch.SetRecords(rt.Append(branch.Records(), r))
}

func (x *BranchingRecord) MarkReachable() {
	x.GetCurrentBranch().SetIsReachable(true)
	x.GetCurrentBranch().SetStartTimeMs(time.Now().UnixMilli())
}

func (x *BranchingRecord) SwitchToNextBranch() {
	x.currentBranchIndex = int(int32(x.currentBranchIndex) + 1)
}

func (x *BranchingRecord) GetBranches() [][]SymbolicRecord {
	out := make([][]SymbolicRecord, 0, len(x.branches))
	for _, log := range x.branches {
		out = append(out, log.Records())
	}
	return out
}

func (x *BranchingRecord) GetBranchInfos() []*BranchInfo { return slices.Clone(x.branches) }

func (x *BranchingRecord) IsReachable(branchIndex int) bool {
	branchIndex = int(int32(branchIndex))
 rt.Assert(branchIndex < len(x.branches), nil)
 if branchIndex < 0 {
  message:=fmt.Sprintf("%d is out of bounds (min 0, max %d)",branchIndex,len(x.branches)-1)
  if len(x.branches)==0 { message=fmt.Sprintf("%d is out of bounds (empty vector)", branchIndex) }
  panic(&rt.Throwable{Name:"java.lang.IndexOutOfBoundsException",Msg:message})
 }
 return x.branches[branchIndex].IsReachable()
}

func (*BranchingRecord) ToTypeString() string { return "branching" }

func (x *BranchingRecord) ToSimpleString() string {
	return x.toSimpleStr.Get(func() string {
		if cond, ok := x.condition.Unpack(); ok {
   if cond==nil { panic(&rt.Throwable{Name:"java.lang.NullPointerException"}) }
			return cond.String()
		}
		return "null"
	})
}

// BranchInfo is the state of a single branch of a BranchingRecord.
type BranchInfo struct {
	isReachable bool
	startTimeMs int64
	records     []SymbolicRecord
}

// NewBranchInfo constructs a BranchInfo with Scala default field values.
func NewBranchInfo() *BranchInfo { return &BranchInfo{records: []SymbolicRecord{}} }

func (b *BranchInfo) IsReachable() bool             { return b.isReachable }
func (b *BranchInfo) SetIsReachable(v bool)         { b.isReachable = v }
func (b *BranchInfo) StartTimeMs() int64            { return b.startTimeMs }
func (b *BranchInfo) SetStartTimeMs(v int64)        { b.startTimeMs = v }
func (b *BranchInfo) Records() []SymbolicRecord     { return slices.Clone(b.records) }
func (b *BranchInfo) SetRecords(v []SymbolicRecord) { b.records = slices.Clone(v) }
