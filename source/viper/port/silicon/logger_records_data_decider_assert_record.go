// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/DeciderAssertRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// DeciderAssertRecord is a data record for a decider assert.
type DeciderAssertRecord struct {
	dataRecordBase
 sourceAssert *sourceDeciderAssertRecordOwner
	term        Term
	timeout     rt.Option[int]
	value       silver.Node
	state       *State
	pcs         *InsertionOrderedSet[Term]
	toSimpleStr rt.Lazy[string]
}

// NewDeciderAssertRecord constructs a DeciderAssertRecord.
func NewDeciderAssertRecord(term Term, timeout rt.Option[int]) *DeciderAssertRecord {
 sourceTermNativeGuard(term)
	if n, ok := timeout.Unpack(); ok { timeout=rt.Some(int(int32(n))) }
 x := &DeciderAssertRecord{term: term, timeout: timeout}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*DeciderAssertRecord) Is_DataRecord()                    {}
func (x *DeciderAssertRecord) Term() Term                      { x.requireOrdinaryAssertRecord(); return x.term }
func (x *DeciderAssertRecord) Timeout() rt.Option[int]         { x.requireOrdinaryAssertRecord(); return x.timeout }
func (x *DeciderAssertRecord) Value() silver.Node              { x.requireOrdinaryAssertRecord(); return x.value }
func (x *DeciderAssertRecord) State() *State                   { x.requireOrdinaryAssertRecord(); return x.state }
func (x *DeciderAssertRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinaryAssertRecord(); return x.pcs }
func (*DeciderAssertRecord) ToTypeString() string              { return "decider assert" }

func (x *DeciderAssertRecord) ToSimpleString() string { x.requireOrdinaryAssertRecord();
	return x.toSimpleStr.Get(func() string {
		if x.term != nil {
			return x.term.String()
		}
		return "null"
	})
}
