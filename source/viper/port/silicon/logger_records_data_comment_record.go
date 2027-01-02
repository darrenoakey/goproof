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
 sourceComment *sourceCommentRecordOwner
	value        silver.Node
	state        *State
	pcs          *InsertionOrderedSet[Term]
	comment      rt.Option[string]
	toSimpleStr  rt.Lazy[string]
	toStringLazy rt.Lazy[string]
}

// NewCommentRecord constructs a CommentRecord.
func NewCommentRecord(str rt.Option[string], s *State, p PathConditionStack) *CommentRecord {
 stack,k:=p.(*LayeredPathConditionStack)
 if s!=nil&&s.sourceInitialState!=nil||(k&&stack!=nil&&stack.sourceStack!=nil){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CommentRecord native construction held"})}
	x := &CommentRecord{comment: str, state: s}
	if p != nil {
		x.pcs = p.Assumptions()
	}
	x.InitSymbolicRecordBase(x)
	return x
}

func (*CommentRecord) Is_DataRecord()                    {}
func (x *CommentRecord) Value() silver.Node              { x.requireOrdinarySourceComment(); return x.value }
func (x *CommentRecord) State() *State                   { x.requireOrdinarySourceComment(); return x.state }
func (x *CommentRecord) Pcs() *InsertionOrderedSet[Term] { x.requireOrdinarySourceComment(); return x.pcs }
func (x *CommentRecord) Comment() rt.Option[string]                 { x.requireOrdinarySourceComment(); return x.comment }
func (*CommentRecord) ToTypeString() string              { return "comment" }

func (x *CommentRecord) ToSimpleString() string {
 if x.sourceComment!=nil{v,k:=sourceCommentRecordString(x,false);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CommentRecord String held"})};return v}
	return x.toSimpleStr.Get(func() string {
		if comment, ok := x.comment.Unpack(); ok {
			return comment
		}
		return "null"
	})
}

func (x *CommentRecord) String() string {
 if x.sourceComment!=nil{v,k:=sourceCommentRecordString(x,true);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CommentRecord String held"})};return v}
	return x.toStringLazy.Get(func() string {
		if comment, ok := x.comment.Unpack(); ok {
			return "comment " + comment
		}
		return "comment <null>"
	})
}
