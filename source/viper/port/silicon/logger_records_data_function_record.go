// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/FunctionRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// FunctionRecord is a data record for a function.
type FunctionRecord struct {
	memberRecordBase
	value       *silver.Function
	pcs         *InsertionOrderedSet[Term]
	toSimpleStr rt.Lazy[string]
}

// NewFunctionRecord constructs a FunctionRecord.
func NewFunctionRecord(v *silver.Function, p PathConditionStack) *FunctionRecord {
	x := &FunctionRecord{value: v}
	x.initMemberRecordBase()
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*FunctionRecord) Is_DataRecord()                    {}
func (*FunctionRecord) Is_MemberRecord()                  {}
func (x *FunctionRecord) Value() silver.Node { if x.value == nil { return nil }; return x.value }
func (x *FunctionRecord) FunctionValue() *silver.Function { return x.value }
func (x *FunctionRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*FunctionRecord) ToTypeString() string              { return "function" }

func (x *FunctionRecord) ToSimpleString() string {
	return x.toSimpleStr.Get(func() string {
		if x.value != nil {
			return x.value.Name()
		}
		return "null"
	})
}
