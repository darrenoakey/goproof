// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/scoping/CloseScopeRecord.scala

package silicon

import (
	"strconv"

	"gobra-direct/viper/rt"
)

// CloseScopeRecord closes the scope of a data record.
type CloseScopeRecord struct {
	scopingRecordBase
	toSimpleStr rt.Lazy[string]
}

// NewCloseScopeRecord constructs a CloseScopeRecord.
func NewCloseScopeRecord(refId int) *CloseScopeRecord {
	x := &CloseScopeRecord{}
	x.InitSymbolicRecordBase(x)
 x.refId = int(int32(refId))
	return x
}

func (*CloseScopeRecord) Is_ScopingRecord()    {}
func (x *CloseScopeRecord) RefId() int         { return x.refId }
func (*CloseScopeRecord) ToTypeString() string { return "close" }

func (x *CloseScopeRecord) ToSimpleString() string {
	return x.toSimpleStr.Get(func() string { return strconv.Itoa(x.refId) })
}
