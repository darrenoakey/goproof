// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/SymbolicRecord.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
 "gobra-direct/viper/silver"
)

// SymbolicRecord is a record in the symbolic-execution log.
type SymbolicRecord interface {
	Is_SymbolicRecord()
	Id() int
	SetId(v int)
	String() string
	ToTypeString() string
	ToSimpleString() string
	GetData(config *LogConfig) *RecordData
}

// symbolicRecordBase holds the state and default behaviour of the SymbolicRecord trait.
type symbolicRecordBase struct {
	rt.SelfHolder
	id int
}

// InitSymbolicRecordBase initialises the trait base with its self reference.
func (b *symbolicRecordBase) InitSymbolicRecordBase(self SymbolicRecord) { b.requireOrdinaryWellformednessRecord();
	b.InitSelf(self)
	b.id = -1
}

func (*symbolicRecordBase) Is_SymbolicRecord() {}

func (b *symbolicRecordBase) Id() int     { b.requireOrdinaryWellformednessRecord(); return b.id }
func (b *symbolicRecordBase) SetId(v int) { b.requireOrdinaryWellformednessRecord(); b.id = int(int32(v)) }

// String is the toString of SymbolicRecord: s"$toTypeString $toSimpleString".
func (b *symbolicRecordBase) String() string { b.requireOrdinaryWellformednessRecord();
	self := b.Self().(SymbolicRecord)
	return fmt.Sprintf("%s %s", self.ToTypeString(), self.ToSimpleString())
}

// GetData is the default getData of SymbolicRecord.
func (b *symbolicRecordBase) GetData(config *LogConfig) *RecordData { b.requireOrdinaryWellformednessRecord();
	return NewRecordData()
}

func(b *symbolicRecordBase)requireOrdinaryWellformednessRecord(){if x,k:=b.Self().(*CommentRecord);k&&x.sourceComment!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CommentRecord inherited native entry held"})};if x,k:=b.Self().(*ProverAssertRecord);k&&x.sourceProverAssert!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ProverAssertRecord inherited native entry held"})};if x,k:=b.Self().(*ConsumeRecord);k&&x.sourceConsume!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ConsumeRecord inherited native entry held"})};if x,k:=b.Self().(*DeciderAssertRecord);k&&x.sourceAssert!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected DeciderAssertRecord inherited raw entry held"})};if x,k:=b.Self().(*ProduceRecord);k&&x.sourceProduce!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ProduceRecord inherited native entry held"})};if x,k:=b.Self().(*DeciderAssumeRecord);k&&x.sourceAssume!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected DeciderAssumeRecord inherited native entry held"})};if x,k:=b.Self().(*EvaluateRecord);k&&x.sourceEvaluate!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected EvaluateRecord inherited native entry held"})};if x,k:=b.Self().(*WellformednessCheckRecord);k&&x.sourceWellformedness!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected WellformednessCheckRecord inherited native entry held"})};if x,k:=b.Self().(*ExecuteRecord);k&&x.sourceExecute!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ExecuteRecord inherited native entry held"})}}
