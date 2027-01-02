// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/structural/JoiningRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// JoiningRecord is a structural record for a join point; it is also a data record.
type JoiningRecord struct {
	dataRecordBase
	structuralRecordBase
	value silver.Node
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewJoiningRecord constructs a JoiningRecord.
func NewJoiningRecord(s *State, p PathConditionStack) *JoiningRecord {
	x := &JoiningRecord{state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*JoiningRecord) Is_DataRecord()                    {}
func (*JoiningRecord) Is_StructuralRecord()              {}
func (x *JoiningRecord) Value() silver.Node              { return x.value }
func (x *JoiningRecord) State() *State                   { return x.state }
func (x *JoiningRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*JoiningRecord) ToTypeString() string              { return "joining" }
