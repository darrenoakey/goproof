// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/structural/StructuralRecord.scala

package silicon

// StructuralRecord is a symbolic record that represents branching/joining structure.
type StructuralRecord interface {
	SymbolicRecord
	Is_StructuralRecord()
}

// structuralRecordBase is the mixin implementation of StructuralRecord.
type structuralRecordBase struct{}

func (*structuralRecordBase) Is_StructuralRecord() {}
