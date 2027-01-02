// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/ConditionalEdgeRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// ConditionalEdgeRecord is a data record for a conditional edge.
type ConditionalEdgeRecord struct {
	dataRecordBase
	value silver.Exp
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewConditionalEdgeRecord constructs a ConditionalEdgeRecord.
func NewConditionalEdgeRecord(v silver.Exp, s *State, p PathConditionStack) *ConditionalEdgeRecord {
	x := &ConditionalEdgeRecord{value: v, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*ConditionalEdgeRecord) Is_DataRecord()                    {}
func (x *ConditionalEdgeRecord) Value() silver.Node              { return x.value }
// ExpValue preserves the concrete Scala ast.Exp accessor. Value bridges
// its covariant return to the inherited Go DataRecord interface.
func (x *ConditionalEdgeRecord) ExpValue() silver.Exp { return x.value }
func (x *ConditionalEdgeRecord) State() *State                   { return x.state }
func (x *ConditionalEdgeRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*ConditionalEdgeRecord) ToTypeString() string              { return "conditional edge" }
