// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/WellformednessCheckRecord.scala

package silicon

import (
 "slices"
 "gobra-direct/viper/rt"
	silver "gobra-direct/viper/silver"
)

// WellformednessCheckRecord is a data record for a wellformedness check.
type WellformednessCheckRecord struct {
	dataRecordBase
 sourceWellformedness *sourceMethodWellformednessRecordOwner
	value      silver.Node
	conditions rt.Option[[]silver.Exp]
	state      *State
	pcs        *InsertionOrderedSet[Term]
}

// NewWellformednessCheckRecord constructs a WellformednessCheckRecord.
func NewWellformednessCheckRecord(v rt.Option[[]silver.Exp], s *State, p PathConditionStack) *WellformednessCheckRecord {
 if s!=nil&&s.sourceInitialState!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WellformednessCheckRecord native constructor held"})}
	x := &WellformednessCheckRecord{conditions: copyWellformednessConditions(v), state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*WellformednessCheckRecord) Is_DataRecord()                    {}
func (x *WellformednessCheckRecord) Value() silver.Node              { x.requireOrdinaryWellformedness(); return x.value }
func (x *WellformednessCheckRecord) Conditions() rt.Option[[]silver.Exp] { x.requireOrdinaryWellformedness(); return copyWellformednessConditions(x.conditions) }
func (x *WellformednessCheckRecord) State() *State                   { x.requireOrdinaryWellformedness(); return x.state }
func (x *WellformednessCheckRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinaryWellformedness(); return x.pcs }
func (*WellformednessCheckRecord) ToTypeString() string              { return "WellformednessCheck" }

func copyWellformednessConditions(v rt.Option[[]silver.Exp])rt.Option[[]silver.Exp]{
 if seq, ok := v.Unpack(); ok { return rt.Some(slices.Clone(seq)) }
 return rt.None[[]silver.Exp]()
}
