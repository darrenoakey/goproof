// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/ConsumeRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// ConsumeRecord is a data record for a consume operation.
type ConsumeRecord struct {
	dataRecordBase
 sourceConsume *sourceMethodConsumeRecordOwner
	value silver.Exp
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewConsumeRecord constructs a ConsumeRecord.
func NewConsumeRecord(v silver.Exp, s *State, p PathConditionStack) *ConsumeRecord {
 if s!=nil&&s.sourceInitialState!=nil||sourceMethodBooleanContractKnown(v)||sourceFunctionContractKnown(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ConsumeRecord native constructor held"})}
	x := &ConsumeRecord{value: v, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*ConsumeRecord) Is_DataRecord()                    {}
func (x *ConsumeRecord) Value() silver.Node { x.requireOrdinaryConsumeRecord(); return x.value }
func (x *ConsumeRecord) ExpValue() silver.Exp { x.requireOrdinaryConsumeRecord(); return x.value }
func (x *ConsumeRecord) State() *State                   { x.requireOrdinaryConsumeRecord(); return x.state }
func (x *ConsumeRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinaryConsumeRecord(); return x.pcs }
func (*ConsumeRecord) ToTypeString() string              { return "consume" }
