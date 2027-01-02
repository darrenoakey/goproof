// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/EvaluateRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// EvaluateRecord is a data record for an evaluation.
type EvaluateRecord struct {
	dataRecordBase
	value silver.Exp
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewEvaluateRecord constructs an EvaluateRecord.
func NewEvaluateRecord(v silver.Exp, s *State, p PathConditionStack) *EvaluateRecord {
	x := &EvaluateRecord{value: v, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*EvaluateRecord) Is_DataRecord()                    {}
func (x *EvaluateRecord) Value() silver.Node { return x.value }
func (x *EvaluateRecord) ExpValue() silver.Exp { return x.value }
func (x *EvaluateRecord) State() *State                   { return x.state }
func (x *EvaluateRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*EvaluateRecord) ToTypeString() string              { return "evaluate" }
