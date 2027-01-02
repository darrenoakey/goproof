// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/ProduceRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
)

// ProduceRecord is a data record for a produce operation.
type ProduceRecord struct {
	dataRecordBase
 sourceProduce *sourceMethodProduceRecordOwner
	value silver.Exp
	state *State
	pcs   *InsertionOrderedSet[Term]
}

// NewProduceRecord constructs a ProduceRecord.
func NewProduceRecord(v silver.Exp, s *State, p PathConditionStack) *ProduceRecord {
 if s!=nil&&s.sourceInitialState!=nil||sourceMethodBooleanContractKnown(v)||sourceFunctionContractKnown(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ProduceRecord native constructor held"})}
	x := &ProduceRecord{value: v, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*ProduceRecord) Is_DataRecord()                    {}
func (x *ProduceRecord) Value() silver.Node { x.requireOrdinaryProduceRecord(); return x.value }
func (x *ProduceRecord) ExpValue() silver.Exp { x.requireOrdinaryProduceRecord(); return x.value }
func (x *ProduceRecord) State() *State                   { x.requireOrdinaryProduceRecord(); return x.state }
func (x *ProduceRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinaryProduceRecord(); return x.pcs }
func (*ProduceRecord) ToTypeString() string              { return "produce" }
