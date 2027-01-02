// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/ExecuteRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// ExecuteRecord is a data record for a statement execution.
type ExecuteRecord struct {
	dataRecordBase
	value silver.Stmt
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewExecuteRecord constructs an ExecuteRecord.
func NewExecuteRecord(v silver.Stmt, s *State, p PathConditionStack) *ExecuteRecord {
	x := &ExecuteRecord{value: v, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*ExecuteRecord) Is_DataRecord()                    {}
func (x *ExecuteRecord) Value() silver.Node { return x.value }
func (x *ExecuteRecord) StmtValue() silver.Stmt { return x.value }
func (x *ExecuteRecord) State() *State                   { return x.state }
func (x *ExecuteRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*ExecuteRecord) ToTypeString() string              { return "execute" }
