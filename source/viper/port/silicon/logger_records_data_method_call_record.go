// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/MethodCallRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// MethodCallRecord is a data record for a method call.
type MethodCallRecord struct {
	dataRecordBase
	value *silver.MethodCall
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewMethodCallRecord constructs a MethodCallRecord.
func NewMethodCallRecord(v *silver.MethodCall, s *State, p PathConditionStack) *MethodCallRecord {
	x := &MethodCallRecord{value: v, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*MethodCallRecord) Is_DataRecord()                    {}
func (x *MethodCallRecord) Value() silver.Node { if x.value == nil { return nil }; return x.value }
func (x *MethodCallRecord) MethodCallValue() *silver.MethodCall { return x.value }
func (x *MethodCallRecord) State() *State                   { return x.state }
func (x *MethodCallRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*MethodCallRecord) ToTypeString() string              { return "method call" }
