// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/RecordData.scala

package silicon

import (
	"gobra-direct/viper/rt"
)

// RecordData is the mutable data collected for a record.
type RecordData struct {
	refId         rt.Option[int]
	isSmtQuery    bool
	smtStatistics rt.Option[rt.Map[string, string]]
	timeMs        rt.Option[int64]
	pos           rt.Option[string]
	lastSMTQuery  rt.Option[Term]
	store         rt.Option[Store]
	heap          rt.Option[Heap]
	oldHeap       rt.Option[Heap]
	pcs           rt.Option[*InsertionOrderedSet[Term]]
}

// NewRecordData constructs a RecordData with all Scala default fields.
func NewRecordData() *RecordData {
	return &RecordData{
		refId:         rt.None[int](),
		isSmtQuery:    false,
		smtStatistics: rt.None[rt.Map[string, string]](),
		timeMs:        rt.None[int64](),
		pos:           rt.None[string](),
		lastSMTQuery:  rt.None[Term](),
		store:         rt.None[Store](),
		heap:          rt.None[Heap](),
		oldHeap:       rt.None[Heap](),
		pcs:           rt.None[*InsertionOrderedSet[Term]](),
	}
}

func (d *RecordData) RefId() rt.Option[int]                            { return d.refId }
func (d *RecordData) SetRefId(v rt.Option[int]) {
 if n,ok:=v.Unpack();ok{v=rt.Some(int(int32(n)))}
 d.refId=v
}
func (d *RecordData) IsSmtQuery() bool                                 { return d.isSmtQuery }
func (d *RecordData) SetIsSmtQuery(v bool)                             { d.isSmtQuery = v }
func (d *RecordData) SmtStatistics() rt.Option[rt.Map[string, string]] { return d.smtStatistics }
func (d *RecordData) SetSmtStatistics(v rt.Option[rt.Map[string, string]]) {
	d.smtStatistics = v
}
func (d *RecordData) TimeMs() rt.Option[int64]                   { return d.timeMs }
func (d *RecordData) SetTimeMs(v rt.Option[int64])               { d.timeMs = v }
func (d *RecordData) Pos() rt.Option[string]                     { return d.pos }
func (d *RecordData) SetPos(v rt.Option[string])                 { d.pos = v }
func (d *RecordData) LastSMTQuery() rt.Option[Term]              { return d.lastSMTQuery }
func (d *RecordData) SetLastSMTQuery(v rt.Option[Term])          { d.lastSMTQuery = v }
func (d *RecordData) Store() rt.Option[Store]                    { return d.store }
func (d *RecordData) SetStore(v rt.Option[Store])                { d.store = v }
func (d *RecordData) Heap() rt.Option[Heap]                      { return d.heap }
func (d *RecordData) SetHeap(v rt.Option[Heap])                  { d.heap = v }
func (d *RecordData) OldHeap() rt.Option[Heap]                   { return d.oldHeap }
func (d *RecordData) SetOldHeap(v rt.Option[Heap])               { d.oldHeap = v }
func (d *RecordData) Pcs() rt.Option[*InsertionOrderedSet[Term]] { return d.pcs }
func (d *RecordData) SetPcs(v rt.Option[*InsertionOrderedSet[Term]]) {
	d.pcs = v
}
