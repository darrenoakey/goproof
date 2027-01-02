// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/DeciderAssumeRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// DeciderAssumeTerms is the ordered iteration required by Scala Iterable[Term].
type DeciderAssumeTerms interface { Iterator() []Term }

// DeciderAssumeRecord is a data record for a decider assume.
type DeciderAssumeRecord struct {
	dataRecordBase
 sourceAssume *sourceDeciderAssumeRecordOwner
	terms       DeciderAssumeTerms
	value       silver.Node
	state       *State
	pcs         *InsertionOrderedSet[Term]
	toSimpleStr rt.Lazy[string]
}

// NewDeciderAssumeRecord constructs a DeciderAssumeRecord.
func NewDeciderAssumeRecord(terms DeciderAssumeTerms) *DeciderAssumeRecord {
	// A nil native pointer carried by the interface denotes Scala null.
 if set, ok := terms.(*InsertionOrderedSet[Term]); ok && set == nil { terms = nil }
 x := &DeciderAssumeRecord{terms: terms}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*DeciderAssumeRecord) Is_DataRecord()                    {}
func (x *DeciderAssumeRecord) Terms() DeciderAssumeTerms                   { x.requireOrdinaryAssumeRecord(); return x.terms }
func (x *DeciderAssumeRecord) Value() silver.Node              { x.requireOrdinaryAssumeRecord(); return x.value }
func (x *DeciderAssumeRecord) State() *State                   { x.requireOrdinaryAssumeRecord(); return x.state }
func (x *DeciderAssumeRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinaryAssumeRecord(); return x.pcs }
func (*DeciderAssumeRecord) ToTypeString() string              { return "decider assume" }

func (x *DeciderAssumeRecord) ToSimpleString() string { x.requireOrdinaryAssumeRecord();
	return x.toSimpleStr.Get(func() string {
		if x.terms != nil {
			return rt.MkString(x.terms.Iterator(), "", " ", "")
		}
		return "null"
	})
}
