// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/scoping/ScopingRecord.scala

package silicon

import (
	"gobra-direct/viper/rt"
)

// ScopingRecord is the trait of open/close scope records.
type ScopingRecord interface {
	SymbolicRecord
	Is_ScopingRecord()
	RefId() int
	TimeMs() int64
	SetTimeMs(v int64)
}

// scopingRecordBase holds the state and behaviour of the ScopingRecord trait.
type scopingRecordBase struct {
	symbolicRecordBase
	refId  int
	timeMs int64
}

func (*scopingRecordBase) Is_ScopingRecord() {}

func (b *scopingRecordBase) RefId() int        { return b.refId }
func (b *scopingRecordBase) TimeMs() int64     { return b.timeMs }
func (b *scopingRecordBase) SetTimeMs(v int64) { b.timeMs = v }

// GetData is the overriding getData of ScopingRecord.
func (b *scopingRecordBase) GetData(config *LogConfig) *RecordData {
	data := b.symbolicRecordBase.GetData(config)
	self := b.Self().(ScopingRecord)
 data.SetRefId(rt.Some(int(int32(self.RefId()))))
 data.SetTimeMs(rt.Some(self.TimeMs()))
	return data
}
