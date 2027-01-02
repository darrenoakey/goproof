// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/ProverAssertRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// ProverAssertRecord is a data record for a prover assert.
type ProverAssertRecord struct {
	dataRecordBase
 sourceProverAssert *sourceProverAssertRecordOwner
	term        Term
	timeout     rt.Option[int]
	value       silver.Node
	state       *State
	pcs         *InsertionOrderedSet[Term]
	statistics  rt.Option[rt.Map[string, string]]
	toSimpleStr rt.Lazy[string]
}

// NewProverAssertRecord constructs a ProverAssertRecord.
func NewProverAssertRecord(term Term, timeout rt.Option[int]) *ProverAssertRecord {
 sourceTermNativeGuard(term)
	if n, ok := timeout.Unpack(); ok { timeout=rt.Some(int(int32(n))) }
 x := &ProverAssertRecord{term: term, timeout: timeout, statistics: rt.None[rt.Map[string, string]]()}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*ProverAssertRecord) Is_DataRecord()                                      {}
func (x *ProverAssertRecord) Term() Term                                        { x.requireOrdinaryProverAssertRecord(); return x.term }
func (x *ProverAssertRecord) Timeout() rt.Option[int]                           { x.requireOrdinaryProverAssertRecord(); return x.timeout }
func (x *ProverAssertRecord) Value() silver.Node                                { x.requireOrdinaryProverAssertRecord(); return x.value }
func (x *ProverAssertRecord) State() *State                                     { x.requireOrdinaryProverAssertRecord(); return x.state }
func (x *ProverAssertRecord) Pcs() *InsertionOrderedSet[Term]                   { x.requireOrdinaryProverAssertRecord(); return x.pcs }
func (x *ProverAssertRecord) Statistics() rt.Option[rt.Map[string, string]]     { x.requireOrdinaryProverAssertRecord(); return x.statistics }
func (x *ProverAssertRecord) SetStatistics(v rt.Option[rt.Map[string, string]]) { x.requireOrdinaryProverAssertRecord(); x.statistics = v }
func (*ProverAssertRecord) ToTypeString() string                                { return "prover assert" }

func (x *ProverAssertRecord) ToSimpleString() string { x.requireOrdinaryProverAssertRecord();
	return x.toSimpleStr.Get(func() string {
		if x.term != nil {
			return x.term.String()
		}
		return "null"
	})
}

// GetData is the getData override of ProverAssertRecord.
func (x *ProverAssertRecord) GetData(config *LogConfig) *RecordData { x.requireOrdinaryProverAssertRecord();
	data := x.dataRecordBase.GetData(config)
	data.SetIsSmtQuery(true)
	data.SetSmtStatistics(x.statistics)
	return data
}
