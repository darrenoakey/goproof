// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/CondExpRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
 "gobra-direct/viper/rt"
)

// CondExpRecord is a data record for a conditional expression.
type CondExpRecord struct {
	dataRecordBase
	value *silver.CondExp
	state *State
	pcs   *InsertionOrderedSet[Term]
	env   rt.Option[string]
}

// NewCondExpRecord constructs a CondExpRecord.
func NewCondExpRecord(v *silver.CondExp, s *State, p PathConditionStack, env rt.Option[string]) *CondExpRecord {
	x := &CondExpRecord{value: v, state: s, env: env}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*CondExpRecord) Is_DataRecord()                    {}
func (x *CondExpRecord) Value() silver.Node { if x.value == nil { return nil }; return x.value }
func (x *CondExpRecord) CondExpValue() *silver.CondExp { return x.value }
func (x *CondExpRecord) State() *State                   { return x.state }
func (x *CondExpRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (x *CondExpRecord) Env() rt.Option[string]                     { return x.env }
func (*CondExpRecord) ToTypeString() string              { return "conditional expression" }
