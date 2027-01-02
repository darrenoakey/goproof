// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/records/data/CommentRecord.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// CommentRecord is a data record carrying a comment string.
type CommentRecord struct {
	dataRecordBase
	value        silver.Node
	state        *State
	pcs          *InsertionOrderedSet[Term]
	comment      rt.Option[string]
	toSimpleStr  rt.Lazy[string]
	toStringLazy rt.Lazy[string]
}

// NewCommentRecord constructs a CommentRecord.
func NewCommentRecord(str rt.Option[string], s *State, p PathConditionStack) *CommentRecord {
	x := &CommentRecord{comment: str, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*CommentRecord) Is_DataRecord()                    {}
func (x *CommentRecord) Value() silver.Node              { return x.value }
func (x *CommentRecord) State() *State                   { return x.state }
func (x *CommentRecord) Pcs() *InsertionOrderedSet[Term] { return x.pcs }
func (x *CommentRecord) Comment() rt.Option[string]                 { return x.comment }
func (*CommentRecord) ToTypeString() string              { return "comment" }

func (x *CommentRecord) ToSimpleString() string {
	return x.toSimpleStr.Get(func() string {
		if comment, ok := x.comment.Unpack(); ok {
			return comment
		}
		return "null"
	})
}

func (x *CommentRecord) String() string {
	return x.toStringLazy.Get(func() string {
		if comment, ok := x.comment.Unpack(); ok {
			return "comment " + comment
		}
		return "comment <null>"
	})
}
