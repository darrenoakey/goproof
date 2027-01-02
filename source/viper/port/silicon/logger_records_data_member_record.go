// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/MemberRecord.scala

package silicon

import (
	"gobra-direct/viper/rt"
)

// MemberRecord is a DataRecord of a method, function or predicate.
type MemberRecord interface {
	DataRecord
	Is_MemberRecord()
	LastFailedProverQuery() rt.Option[Term]
	SetLastFailedProverQuery(v rt.Option[Term])
}

// memberRecordBase holds the state and behaviour of the MemberRecord trait.
type memberRecordBase struct {
	dataRecordBase
	lastFailedProverQuery rt.Option[Term]
}

// initMemberRecordBase initialises the member record state.
func (b *memberRecordBase) initMemberRecordBase() {
	b.lastFailedProverQuery = rt.None[Term]()
}

func (*memberRecordBase) Is_MemberRecord() {}

func (b *memberRecordBase) LastFailedProverQuery() rt.Option[Term] { return b.lastFailedProverQuery }
func (b *memberRecordBase) SetLastFailedProverQuery(v rt.Option[Term]) {
	b.lastFailedProverQuery = v
}

// GetData is the overriding getData of MemberRecord.
func (b *memberRecordBase) GetData(config *LogConfig) *RecordData {
	data := b.dataRecordBase.GetData(config)
	data.SetLastSMTQuery(b.lastFailedProverQuery)
	return data
}
