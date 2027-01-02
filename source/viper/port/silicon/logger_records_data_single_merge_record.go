// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/SingleMergeRecord.scala

package silicon

import (
 "slices"
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// SingleMergeRecord is a data record for a single merge.
type SingleMergeRecord struct {
 sourceEmptyMerge *sourceEmptySingleMergeRecordOwner
	dataRecordBase
	destChunks  rt.Option[[]Chunk]
	newChunks   rt.Option[[]Chunk]
	value       silver.Node
	state       *State
	pcs         *InsertionOrderedSet[Term]
	toSimpleStr rt.Lazy[string]
	toStringLzy rt.Lazy[string]
}

// NewSingleMergeRecord constructs a SingleMergeRecord.
func NewSingleMergeRecord(destChunks rt.Option[[]Chunk], newChunks rt.Option[[]Chunk], p PathConditionStack) *SingleMergeRecord {
 if stack,k:=p.(*LayeredPathConditionStack);k&&stack!=nil&&stack.sourceStack!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SingleMergeRecord native constructor held"})}
	x := &SingleMergeRecord{destChunks: copyMergeChunks(destChunks), newChunks: copyMergeChunks(newChunks)}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*SingleMergeRecord) Is_DataRecord()                    {}
func (x *SingleMergeRecord) DestChunks() rt.Option[[]Chunk] { x.requireOrdinaryEmptySingleMerge();return copyMergeChunks(x.destChunks) }
func (x *SingleMergeRecord) NewChunks() rt.Option[[]Chunk] { x.requireOrdinaryEmptySingleMerge();return copyMergeChunks(x.newChunks) }
func (x *SingleMergeRecord) Value() silver.Node              { x.requireOrdinaryEmptySingleMerge();return x.value }
func (x *SingleMergeRecord) State() *State                   { x.requireOrdinaryEmptySingleMerge();return x.state }
func (x *SingleMergeRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinaryEmptySingleMerge();return x.pcs }
func (*SingleMergeRecord) ToTypeString() string              { return "single merge" }

func copyMergeChunks(chunks rt.Option[[]Chunk])rt.Option[[]Chunk] {
 if seq, ok := chunks.Unpack(); ok { return rt.Some(slices.Clone(seq)) }
 return rt.None[[]Chunk]()
}

func (x *SingleMergeRecord) ToSimpleString() string { x.requireOrdinaryEmptySingleMerge();
	return x.toSimpleStr.Get(func() string {
		dst, dstPresent := x.destChunks.Unpack()
  src, srcPresent := x.newChunks.Unpack()
  if dstPresent && srcPresent {
			return rt.MkString(rt.Concat(dst, src), "", " ", "")
		}
		return "SingleMerge <null>"
	})
}

func (x *SingleMergeRecord) String() string { x.requireOrdinaryEmptySingleMerge();
	return x.toStringLzy.Get(func() string {
		dst, dstPresent := x.destChunks.Unpack()
  src, srcPresent := x.newChunks.Unpack()
  if dstPresent && srcPresent {
			newChunksString := rt.MkString(src, "", " ", "")
			if newChunksString == "" {
				return "single merge " + rt.MkString(dst, "", " ", "") + " <="
			}
			return "single merge " + rt.MkString(dst, "", " ", "") + " <= " + newChunksString
		}
		return "SingleMerge <null>"
	})
}
