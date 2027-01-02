// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/chunks/ChunksInterfaces.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Chunk: trait Chunk
type Chunk interface {
	Is_Chunk()
	Perm() Term
	PermExp() rt.Option[silver.Exp]
	Substitute(terms rt.Map[Term, Term]) Chunk
}

// ChunkIdentifer: trait ChunkIdentifer
type ChunkIdentifer interface {
	Is_ChunkIdentifer()
}

// MaskHeapChunk: trait MaskHeapChunk extends Chunk
type MaskHeapChunk interface {
	Chunk
	Is_MaskHeapChunk()
	ResourceID() ResourceID
	Resource() any
	Mask() Term
	Heap() Term
}

// GeneralChunk: trait GeneralChunk extends Chunk
//
// The members refined by NonQuantifiedChunk, QuantifiedChunk and QuantifiedBasicChunk, and substitute (declared by
// Chunk), keep the result type of their root declaration; callers cast.
type GeneralChunk interface {
	Chunk
	Is_GeneralChunk()
	ResourceID() ResourceID
	Id() ChunkIdentifer
	ApplyCondition(newCond Term, newCondExp rt.Option[silver.Exp]) GeneralChunk
	PermMinus(perm Term, permExp rt.Option[silver.Exp]) GeneralChunk
	PermPlus(perm Term, permExp rt.Option[silver.Exp]) GeneralChunk
	WithPerm(newPerm Term, newPermExp rt.Option[silver.Exp]) GeneralChunk
	PermScale(perm Term, permExp rt.Option[silver.Exp]) GeneralChunk
	Tag() rt.Option[int]
}

// NonQuantifiedChunk: trait NonQuantifiedChunk extends GeneralChunk
type NonQuantifiedChunk interface {
	GeneralChunk
	Is_NonQuantifiedChunk()
	Args() []Term
	ArgsExp() rt.Option[[]silver.Exp]
	Snap() Term
	WithSnap(snap Term, snapExp rt.Option[silver.Exp]) NonQuantifiedChunk
}

// QuantifiedChunk: trait QuantifiedChunk extends GeneralChunk
type QuantifiedChunk interface {
	GeneralChunk
	Is_QuantifiedChunk()
	QuantifiedVars() []*Var
	QuantifiedVarExps() rt.Option[[]*silver.LocalVarDecl]
	Invs() []*InverseFunctions
	OrgCondition() Term
	SnapshotMap() Term
	ValueAt(arguments []Term) Term
	WithSnapshotMap(snap Term) QuantifiedChunk
}
