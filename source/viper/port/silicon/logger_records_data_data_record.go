// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/DataRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// DataRecord is a symbolic record that carries a Silver node and path conditions.
type DataRecord interface {
	SymbolicRecord
	Is_DataRecord()
	Value() silver.Node
	// TODO: It would be nicer to use the PathConditionStack instead of the
	// Decider's internal representation for the pcs.
	// However, the recording happens to early such that the wrong
	// PathConditionStack Object is stored when using the PathConditionStack
	// TODO: Oops.
	Pcs() *InsertionOrderedSet[Term]
}

// dataRecordBase holds the concrete members of trait DataRecord.
type dataRecordBase struct {
	symbolicRecordBase
	toSimpleString rt.Lazy[string]
 toString rt.Lazy[string]
}

func (*dataRecordBase) Is_DataRecord() {}

// String is the lazy override of SymbolicRecord.toString.
func (b *dataRecordBase) String()string{ b.symbolicRecordBase.requireOrdinaryWellformednessRecord();
 return b.toString.Get(func()string{return b.symbolicRecordBase.String()})
}

// ToSimpleString is the lazy default of DataRecord: if (value != null) value.toString() else "null".
func (b *dataRecordBase) ToSimpleString() string { b.symbolicRecordBase.requireOrdinaryWellformednessRecord();
	return b.toSimpleString.Get(func() string {
		if v := b.Self().(DataRecord).Value(); v != nil {
			return v.String()
		}
		return "null"
	})
}

// GetData is the getData override of DataRecord.
func (b *dataRecordBase) GetData(config *LogConfig) *RecordData { b.symbolicRecordBase.requireOrdinaryWellformednessRecord();
	self := b.Self().(DataRecord)
	data := b.symbolicRecordBase.GetData(config)
	if v := self.Value(); v != nil {
		if posValue, ok := v.(silver.Positioned); ok {
			data.SetPos(rt.Some(SourceLineColumn(posValue.(interface{silver.Node;silver.Positioned}))))
		}
	}
	if self.Pcs() != nil && config.IncludePcs() {
		data.SetPcs(rt.Some(self.Pcs()))
	}
	return data
}
