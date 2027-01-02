// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/typeless/Comments.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// The default translator configuration must construct typeless.NewComments.
package typeless

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// Comments precedes each encoded statement with a comment that shows the Gobra statement.
type Comments struct {
	combinators.Encoding
}

// NewComments creates a Comments encoding.
func NewComments() *Comments {
	e := &Comments{}
	e.Encoding = &combinators.EncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

var _ combinators.Encoding = (*Comments)(nil)

// ExtendStatement is override def extendStatement. It is defined for all statements.
func (c *Comments) ExtendStatement(_ combinators.Context) rt.PF[in.Stmt, combinators.Extension[util.CodeWriter[vpr.Stmt]]] {
	return func(s in.Stmt) (combinators.Extension[util.CodeWriter[vpr.Stmt]], bool) {
		return func(x util.CodeWriter[vpr.Stmt]) util.CodeWriter[vpr.Stmt] {
			return util.Map(x, func(v vpr.Stmt) vpr.Stmt { return c.StmtComment(s, v) })
		}, true
	}
}

// StmtComment is def stmtComment.
func (c *Comments) StmtComment(x in.Stmt, res vpr.Stmt) vpr.Stmt {
	if _, ok := x.(*in.Seqn); ok {
		return res
	}
	// Scala: x.formattedShort
	return util.PrependComment(in.FormattedShort(x), res)
}
