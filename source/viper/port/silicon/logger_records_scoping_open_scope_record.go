// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/scoping/OpenScopeRecord.scala

package silicon

import (
	"strconv"

	"gobra-direct/viper/rt"
)

// OpenScopeRecord opens the scope of a data record.
type OpenScopeRecord struct {
	scopingRecordBase
	toSimpleStr rt.Lazy[string]
}

// NewOpenScopeRecord constructs an OpenScopeRecord; refId is taken from the referenced data record.
func NewOpenScopeRecord(ref DataRecord) *OpenScopeRecord {
	x := &OpenScopeRecord{}
	x.InitSymbolicRecordBase(x)
 if ref==nil { panic(&rt.Throwable{Name:"java.lang.NullPointerException"}) }
 x.refId = int(int32(ref.Id()))
	return x
}

func (*OpenScopeRecord) Is_ScopingRecord()    {}
func (x *OpenScopeRecord) RefId() int         { return x.refId }
func (*OpenScopeRecord) ToTypeString() string { return "open" }

func (x *OpenScopeRecord) ToSimpleString() string {
	return x.toSimpleStr.Get(func() string { return strconv.Itoa(x.refId) })
}
