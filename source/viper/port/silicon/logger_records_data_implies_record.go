// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/ImpliesRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"
 "gobra-direct/viper/rt"
)

// ImpliesRecord is a data record for an implication.
type ImpliesRecord struct {
	dataRecordBase
	value *silver.Implies
	state *State
	pcs   *InsertionOrderedSet[Term]
	env   rt.Option[string]
}

// NewImpliesRecord constructs an ImpliesRecord.
func NewImpliesRecord(v *silver.Implies, s *State, p PathConditionStack, env rt.Option[string]) *ImpliesRecord {
	x := &ImpliesRecord{value: v, state: s, env: env}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*ImpliesRecord) Is_DataRecord()                    {}
func (x *ImpliesRecord) Value() silver.Node { if x.value == nil { return nil }; return x.value }
func (x *ImpliesRecord) ImpliesValue() *silver.Implies { return x.value }
func (x *ImpliesRecord) State() *State                   { return x.state }
func (x *ImpliesRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (x *ImpliesRecord) Env() rt.Option[string]                     { return x.env }
func (*ImpliesRecord) ToTypeString() string              { return "implies" }
