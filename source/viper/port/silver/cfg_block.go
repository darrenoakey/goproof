// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/Block.scala

package silver

import (
	"fmt"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

// A basic block of a control flow graph.
//
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type Block[S, E any] interface {
	Is_Block()
	// Returns the id of the basic block.
	//
	// @return The id of the basic block.
	Id() int
	// Returns the list of elements stored in the basic block.
	//
	// @return The list of elements stored in the basic block.
	Elements() []rt.Either[S, E]
}

type BlockObjT struct{ id atomic.Int32; sourceCfgBlock *sourceCfgBlockModuleOwner;sourceNativeCfgBlock bool }

var BlockObj = &BlockObjT{}

func (x *BlockObjT) NextId() int { if x.sourceCfgBlock!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG block native id counter held"})};x.sourceNativeCfgBlock=true;return int(x.id.Add(1)) }

// A basic block containing statements.
//
// @param id     The id of the basic block.
// @param stmts  The list of statements of the basic block.
// @param invs   The list of invariants of this basic block *in case* it turns out to be a loop head.
// @param loopId The loopId of this basic block *in case* it turns out to be a loop head.
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type StatementBlock[S, E any] struct {
 sourceCfgStatement *sourceCfgStatementBlockOwner[S,E]
	id       int
	stmts    []S
	invs     rt.Option[[]E]
	loopId   rt.Option[rt.Option[int]]
	elements rt.Lazy[[]rt.Either[S, E]]
}

func newStatementBlock[S, E any](id int, stmts []S, invs rt.Option[[]E], loopId rt.Option[rt.Option[int]]) *StatementBlock[S, E] {
	return &StatementBlock[S, E]{id: id, stmts: stmts, invs: invs, loopId: loopId}
}

func (*StatementBlock[S, E]) Is_Block()                           {}
func (b *StatementBlock[S, E]) Id() int                           { if b.sourceCfgStatement!=nil&&!sourceCfgStatementBlockKnown(b){panic(SourceAnnotationInfoUnavailable{Stage:"source CFG block id owner"})};return b.id }
func (b *StatementBlock[S, E]) Stmts() []S                        { b.requireOrdinaryCfgStatement();return b.stmts }
func (b *StatementBlock[S, E]) Invs() rt.Option[[]E]              { b.requireOrdinaryCfgStatement();return b.invs }
func (b *StatementBlock[S, E]) LoopId() rt.Option[rt.Option[int]] { b.requireOrdinaryCfgStatement();return b.loopId }
func (b *StatementBlock[S, E]) Elements() []rt.Either[S, E] {
 b.requireOrdinaryCfgStatement();
	return b.elements.Get(func() []rt.Either[S, E] {
		return rt.Map1(b.stmts, rt.Left[S, E])
	})
}
func (b *StatementBlock[S, E]) String() string {
 if b.sourceCfgStatement!=nil&&!sourceCfgStatementBlockKnown(b){panic(SourceAnnotationInfoUnavailable{Stage:"source CFG block string owner"})}
	return fmt.Sprintf("StatementBlock(%d)", b.id)
}

type StatementBlockObjT struct{ _ byte }

var StatementBlockObj = &StatementBlockObjT{}

func (*StatementBlockObjT) Apply[S, E any](stmts []S) *StatementBlock[S, E] {
	return newStatementBlock[S, E](BlockObj.NextId(), stmts, rt.None[[]E](), rt.None[rt.Option[int]]())
}
func (*StatementBlockObjT) Apply2[S, E any](stmts []S, invs []E, loopId rt.Option[int]) *StatementBlock[S, E] {
	return newStatementBlock[S, E](BlockObj.NextId(), stmts, rt.Some(invs), rt.Some(loopId))
}
func (*StatementBlockObjT) Unapply[S, E any](block *StatementBlock[S, E]) rt.Option[[]S] {
	return rt.Some(block.Stmts())
}

// A basic block containing a precondition.
//
// @param id   The id of the basic block.
// @param pres The list of preconditions of the basic block.
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type PreconditionBlock[S, E any] struct {
	id       int
	pres     []E
	elements rt.Lazy[[]rt.Either[S, E]]
}

func newPreconditionBlock[S, E any](id int, pres []E) *PreconditionBlock[S, E] {
	return &PreconditionBlock[S, E]{id: id, pres: pres}
}

func (*PreconditionBlock[S, E]) Is_Block()   {}
func (b *PreconditionBlock[S, E]) Id() int   { return b.id }
func (b *PreconditionBlock[S, E]) Pres() []E { return b.pres }
func (b *PreconditionBlock[S, E]) Elements() []rt.Either[S, E] {
	return b.elements.Get(func() []rt.Either[S, E] {
		return rt.Map1(b.pres, rt.Right[S, E])
	})
}
func (b *PreconditionBlock[S, E]) String() string {
	return fmt.Sprintf("PreconditionBlock(%d)", b.id)
}

type PreconditionBlockObjT struct{ _ byte }

var PreconditionBlockObj = &PreconditionBlockObjT{}

func (*PreconditionBlockObjT) Apply[S, E any](pres []E) *PreconditionBlock[S, E] {
	return newPreconditionBlock[S, E](BlockObj.NextId(), pres)
}
func (*PreconditionBlockObjT) Unapply[S, E any](block *PreconditionBlock[S, E]) rt.Option[[]E] {
	return rt.Some(block.Pres())
}

// A basic block containing a postcondition.
//
// @param id    The id of the basic block.
// @param posts The list of postconditions of the basic block.
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type PostconditionBlock[S, E any] struct {
	id       int
	posts    []E
	elements rt.Lazy[[]rt.Either[S, E]]
}

func newPostconditionBlock[S, E any](id int, posts []E) *PostconditionBlock[S, E] {
	return &PostconditionBlock[S, E]{id: id, posts: posts}
}

func (*PostconditionBlock[S, E]) Is_Block()    {}
func (b *PostconditionBlock[S, E]) Id() int    { return b.id }
func (b *PostconditionBlock[S, E]) Posts() []E { return b.posts }
func (b *PostconditionBlock[S, E]) Elements() []rt.Either[S, E] {
	return b.elements.Get(func() []rt.Either[S, E] {
		return rt.Map1(b.posts, rt.Right[S, E])
	})
}
func (b *PostconditionBlock[S, E]) String() string {
	return fmt.Sprintf("PostconditionBlock(%d)", b.id)
}

type PostconditionBlockObjT struct{ _ byte }

var PostconditionBlockObj = &PostconditionBlockObjT{}

func (*PostconditionBlockObjT) Apply[S, E any](posts []E) *PostconditionBlock[S, E] {
	return newPostconditionBlock[S, E](BlockObj.NextId(), posts)
}
func (*PostconditionBlockObjT) Unapply[S, E any](block *PostconditionBlock[S, E]) rt.Option[[]E] {
	return rt.Some(block.Posts())
}

// A basic block containing representing a loop head with a list of invariants
// and a list of statements.
//
// @param id    The id of the basic block.
// @param invs  The list of invariants of the basic block.
// @param stmts The list of statements of the basic block.
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type LoopHeadBlock[S, E any] struct {
	id       int
	invs     []E
	stmts    []S
	loopId   rt.Option[int]
	elements rt.Lazy[[]rt.Either[S, E]]
}

func newLoopHeadBlock[S, E any](id int, invs []E, stmts []S, loopId rt.Option[int]) *LoopHeadBlock[S, E] {
	return &LoopHeadBlock[S, E]{id: id, invs: invs, stmts: stmts, loopId: loopId}
}

func (*LoopHeadBlock[S, E]) Is_Block()                {}
func (b *LoopHeadBlock[S, E]) Id() int                { return b.id }
func (b *LoopHeadBlock[S, E]) Invs() []E              { return b.invs }
func (b *LoopHeadBlock[S, E]) Stmts() []S             { return b.stmts }
func (b *LoopHeadBlock[S, E]) LoopId() rt.Option[int] { return b.loopId }
func (b *LoopHeadBlock[S, E]) Elements() []rt.Either[S, E] {
	return b.elements.Get(func() []rt.Either[S, E] {
		return rt.Concat(rt.Map1(b.invs, rt.Right[S, E]), rt.Map1(b.stmts, rt.Left[S, E]))
	})
}
func (b *LoopHeadBlock[S, E]) String() string {
	ids := fmt.Sprintf("%d", b.id)
	if b.loopId.IsDefined() {
		ids = fmt.Sprintf("%d, %d", b.id, b.loopId.Get())
	}
	return fmt.Sprintf("LoopHeadBlock(%s)", ids)
}

type LoopHeadBlockObjT struct{ _ byte }

var LoopHeadBlockObj = &LoopHeadBlockObjT{}

func (*LoopHeadBlockObjT) Apply[S, E any](invs []E, stmts []S, loopId rt.Option[int]) *LoopHeadBlock[S, E] {
	return newLoopHeadBlock[S, E](BlockObj.NextId(), invs, stmts, loopId)
}
func (*LoopHeadBlockObjT) Unapply[S, E any](block *LoopHeadBlock[S, E]) rt.Option[rt.Tuple3[[]E, []S, rt.Option[int]]] {
	return rt.Some(rt.T3(block.Invs(), block.Stmts(), block.LoopId()))
}
