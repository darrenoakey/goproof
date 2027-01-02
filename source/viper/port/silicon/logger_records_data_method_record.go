// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/MethodRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// MethodRecord is a data record for a method.
type MethodRecord struct {
	memberRecordBase
	value       *silver.Method
	pcs         *InsertionOrderedSet[Term]
	toSimpleStr rt.Lazy[string]
}

// NewMethodRecord constructs a MethodRecord.
func NewMethodRecord(v *silver.Method, p PathConditionStack) *MethodRecord {
	x := &MethodRecord{value: v}
	x.initMemberRecordBase()
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*MethodRecord) Is_DataRecord()                    {}
func (*MethodRecord) Is_MemberRecord()                  {}
func (x *MethodRecord) Value() silver.Node { if x.value == nil { return nil }; return x.value }
func (x *MethodRecord) MethodValue() *silver.Method { return x.value }
func (x *MethodRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (*MethodRecord) ToTypeString() string              { return "method" }

func (x *MethodRecord) ToSimpleString() string {
	return x.toSimpleStr.Get(func() string {
		if x.value != nil {
			return x.value.Name()
		}
		return "null"
	})
}
