// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/state/chunks/ChunkFactory.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// ChunkFactory: trait ChunkFactory
type ChunkFactory interface {
	CreateBasicChunk(resourceID BaseID, id *BasicChunkIdentifier, args []Term, argsExp rt.Option[[]silver.Exp], snap Term, snapExp rt.Option[silver.Exp], perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int], analysisInfos *AnalysisInfosForChunks) *BasicChunk
	CreateQuantifiedFieldChunk(id *BasicChunkIdentifier, fvf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonRcvr rt.Option[Term], singletonRcvrExp rt.Option[silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedFieldChunk
	CreateQuantifiedPredicateChunk(id *BasicChunkIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], psf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedPredicateChunk
	CreateQuantifiedMagicWandChunk(id *MagicWandIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], wsf Term, orgCondition Term, perm Term, permExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedMagicWandChunk
	CreateMagicWandChunk(id *MagicWandIdentifier, bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]], args []Term, argsExp rt.Option[[]silver.Exp], snap *MagicWandSnapshot, perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int], analysisInfos *AnalysisInfosForChunks) *MagicWandChunk
	CreateBasicMaskHeapChunk(resourceID ResourceID, resource any, mask Term, heap Term, analysisInfos *AnalysisInfosForChunks) *BasicMaskHeapChunk
	ApplyCondition(chunk GeneralChunk, newCond Term, newCondExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk
	PermMinus(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) GeneralChunk
	PermMinus2(chunk QuantifiedBasicChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) QuantifiedBasicChunk
	PermPlus(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk
	WithPerm(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk
	WithPermNonQuantifiedChunk(chunk NonQuantifiedChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) NonQuantifiedChunk
	PermScale(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk
	Substitute(chunk GeneralChunk, terms rt.Map[Term, Term], analysisInfos *AnalysisInfosForChunks) GeneralChunk
	Substitute2(chunk Chunk, terms rt.Map[Term, Term], analysisInfos *AnalysisInfosForChunks) Chunk
	WithSnapshotMap(chunk QuantifiedChunk, snap Term, analysisInfos *AnalysisInfosForChunks) QuantifiedChunk
	WithSnap(chunk NonQuantifiedChunk, snap Term, snapExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) NonQuantifiedChunk
}

// DefaultChunkFactory: class DefaultChunkFactory extends ChunkFactory
type DefaultChunkFactory struct{sourceFactory *DefaultChunkFactory}

func NewDefaultChunkFactory() *DefaultChunkFactory { return &DefaultChunkFactory{} }

// CreateBasicChunk: override def createBasicChunk(...): BasicChunk
func (f *DefaultChunkFactory) CreateBasicChunk(resourceID BaseID, id *BasicChunkIdentifier, args []Term, argsExp rt.Option[[]silver.Exp], snap Term, snapExp rt.Option[silver.Exp], perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int], analysisInfos *AnalysisInfosForChunks) *BasicChunk { f.requireOrdinarySourceChunkFactory();
	return BasicChunkObj.Apply(resourceID, id, args, argsExp, snap, snapExp, perm, permExp, tag)
}

// CreateQuantifiedFieldChunk: override def createQuantifiedFieldChunk(...): QuantifiedFieldChunk
func (f *DefaultChunkFactory) CreateQuantifiedFieldChunk(id *BasicChunkIdentifier, fvf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonRcvr rt.Option[Term], singletonRcvrExp rt.Option[silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedFieldChunk { f.requireOrdinarySourceChunkFactory();
	return QuantifiedFieldChunkObj.Apply(id, fvf, orgCondition, condition, conditionExp, permValue, permValueExp, invs, singletonRcvr, singletonRcvrExp, tag, hints)
}

// CreateQuantifiedPredicateChunk: override def createQuantifiedPredicateChunk(...): QuantifiedPredicateChunk
func (f *DefaultChunkFactory) CreateQuantifiedPredicateChunk(id *BasicChunkIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], psf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedPredicateChunk { f.requireOrdinarySourceChunkFactory();
	return QuantifiedPredicateChunkObj.Apply(id, quantifiedVars, quantifiedVarExps, psf, orgCondition, condition, conditionExp, permValue, permValueExp, invs, singletonArgs, singletonArgExps, tag, hints)
}

// CreateQuantifiedMagicWandChunk: override def createQuantifiedMagicWandChunk(...): QuantifiedMagicWandChunk
func (f *DefaultChunkFactory) CreateQuantifiedMagicWandChunk(id *MagicWandIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], wsf Term, orgCondition Term, perm Term, permExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedMagicWandChunk { f.requireOrdinarySourceChunkFactory();
	return QuantifiedMagicWandChunkObj.Apply(id, quantifiedVars, quantifiedVarExps, wsf, orgCondition, perm, permExp, invs, singletonArgs, singletonArgExps, tag, hints)
}

// CreateMagicWandChunk: override def createMagicWandChunk(...): MagicWandChunk
func (f *DefaultChunkFactory) CreateMagicWandChunk(id *MagicWandIdentifier, bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]], args []Term, argsExp rt.Option[[]silver.Exp], snap *MagicWandSnapshot, perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int], analysisInfos *AnalysisInfosForChunks) *MagicWandChunk { f.requireOrdinarySourceChunkFactory();
	return MagicWandChunkObj.Apply(id, bindings, args, argsExp, snap, perm, permExp, tag)
}

// CreateBasicMaskHeapChunk: def createBasicMaskHeapChunk(resourceID, resource, mask, heap, analysisInfos): BasicMaskHeapChunk = BasicMaskHeapChunk(...)
func (f *DefaultChunkFactory) CreateBasicMaskHeapChunk(resourceID ResourceID, resource any, mask Term, heap Term, analysisInfos *AnalysisInfosForChunks) *BasicMaskHeapChunk { f.requireOrdinarySourceChunkFactory();
	return BasicMaskHeapChunkObj.Apply(resourceID, resource, mask, heap)
}

// ApplyCondition: def applyCondition(chunk, newCond, newCondExp, analysisInfos): GeneralChunk = chunk.applyCondition(newCond, newCondExp)
func (f *DefaultChunkFactory) ApplyCondition(chunk GeneralChunk, newCond Term, newCondExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.ApplyCondition(newCond, newCondExp)
}

// PermMinus: def permMinus(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk = chunk.permMinus(newPerm, newPermExp)
func (f *DefaultChunkFactory) PermMinus(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) GeneralChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.PermMinus(newPerm, newPermExp)
}

// PermMinus2: def permMinus(chunk: QuantifiedBasicChunk, ...): QuantifiedBasicChunk = chunk.permMinus(newPerm, newPermExp)
func (f *DefaultChunkFactory) PermMinus2(chunk QuantifiedBasicChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) QuantifiedBasicChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.PermMinus(newPerm, newPermExp).(QuantifiedBasicChunk)
}

// PermPlus: def permPlus(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk = chunk.permPlus(newPerm, newPermExp)
func (f *DefaultChunkFactory) PermPlus(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.PermPlus(newPerm, newPermExp)
}

// WithPerm: def withPerm(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk = chunk.withPerm(newPerm, newPermExp)
func (f *DefaultChunkFactory) WithPerm(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.WithPerm(newPerm, newPermExp)
}

// WithPermNonQuantifiedChunk: def withPermNonQuantifiedChunk(chunk, newPerm, newPermExp, analysisInfos): NonQuantifiedChunk = chunk.withPerm(newPerm, newPermExp)
func (f *DefaultChunkFactory) WithPermNonQuantifiedChunk(chunk NonQuantifiedChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) NonQuantifiedChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.WithPerm(newPerm, newPermExp).(NonQuantifiedChunk)
}

// PermScale: def permScale(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk = chunk.permScale(newPerm, newPermExp)
func (f *DefaultChunkFactory) PermScale(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.PermScale(newPerm, newPermExp)
}

// Substitute: def substitute(chunk: GeneralChunk, terms, analysisInfos): GeneralChunk = chunk.substitute(terms)
func (f *DefaultChunkFactory) Substitute(chunk GeneralChunk, terms rt.Map[Term, Term], analysisInfos *AnalysisInfosForChunks) GeneralChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.Substitute(terms).(GeneralChunk)
}

// Substitute2: def substitute(chunk: Chunk, terms, analysisInfos): Chunk = chunk.substitute(terms)
func (f *DefaultChunkFactory) Substitute2(chunk Chunk, terms rt.Map[Term, Term], analysisInfos *AnalysisInfosForChunks) Chunk { f.requireOrdinarySourceChunkFactory();
	return chunk.Substitute(terms)
}

// WithSnapshotMap: def withSnapshotMap(chunk, snap, analysisInfos): QuantifiedChunk = chunk.withSnapshotMap(snap)
func (f *DefaultChunkFactory) WithSnapshotMap(chunk QuantifiedChunk, snap Term, analysisInfos *AnalysisInfosForChunks) QuantifiedChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.WithSnapshotMap(snap)
}

// WithSnap: def withSnap(chunk, snap, snapExp, analysisInfos): NonQuantifiedChunk = chunk.withSnap(snap, snapExp)
func (f *DefaultChunkFactory) WithSnap(chunk NonQuantifiedChunk, snap Term, snapExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) NonQuantifiedChunk { f.requireOrdinarySourceChunkFactory();
	return chunk.WithSnap(snap, snapExp)
}
