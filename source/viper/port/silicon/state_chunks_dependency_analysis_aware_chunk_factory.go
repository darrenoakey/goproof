// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/state/chunks/DependencyAnalysisAwareChunkFactory.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisAwareChunkFactory: class DependencyAnalysisAwareChunkFactory(decider: Decider with DependencyAnalysisHandler) extends ChunkFactory
type DependencyAnalysisAwareChunkFactory struct {
	decider DependencyAnalysisHandler
}

func NewDependencyAnalysisAwareChunkFactory(decider DependencyAnalysisHandler) *DependencyAnalysisAwareChunkFactory {
	return &DependencyAnalysisAwareChunkFactory{decider: decider}
}

// CreateBasicChunk: override def createBasicChunk(...)
func (f *DependencyAnalysisAwareChunkFactory) CreateBasicChunk(resourceID BaseID, id *BasicChunkIdentifier, args []Term, argsExp rt.Option[[]silver.Exp], snap Term, snapExp rt.Option[silver.Exp], perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int], analysisInfos *AnalysisInfosForChunks) *BasicChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return BasicChunkObj.Apply(resourceID, id, args, argsExp, snap, snapExp, finalPerm, permExp, tag)
	}, perm, analysisInfos).(*BasicChunk)
}

// CreateQuantifiedFieldChunk: override def createQuantifiedFieldChunk(...)
func (f *DependencyAnalysisAwareChunkFactory) CreateQuantifiedFieldChunk(id *BasicChunkIdentifier, fvf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonRcvr rt.Option[Term], singletonRcvrExp rt.Option[silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedFieldChunk {
	return f.decider.RegisterChunk(func(perm Term) GeneralChunk {
		return QuantifiedFieldChunkObj.Apply(id, fvf, orgCondition, condition, conditionExp, perm, permValueExp, invs, singletonRcvr, singletonRcvrExp, tag, hints)
	}, permValue, analysisInfos).(*QuantifiedFieldChunk)
}

// CreateQuantifiedPredicateChunk: override def createQuantifiedPredicateChunk(...)
func (f *DependencyAnalysisAwareChunkFactory) CreateQuantifiedPredicateChunk(id *BasicChunkIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], psf Term, orgCondition Term, condition Term, conditionExp rt.Option[silver.Exp], permValue Term, permValueExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedPredicateChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return QuantifiedPredicateChunkObj.Apply(id, quantifiedVars, quantifiedVarExps, psf, orgCondition, condition, conditionExp, finalPerm, permValueExp, invs, singletonArgs, singletonArgExps, tag, hints)
	}, permValue, analysisInfos).(*QuantifiedPredicateChunk)
}

// CreateQuantifiedMagicWandChunk: override def createQuantifiedMagicWandChunk(...)
func (f *DependencyAnalysisAwareChunkFactory) CreateQuantifiedMagicWandChunk(id *MagicWandIdentifier, quantifiedVars []*Var, quantifiedVarExps rt.Option[[]*silver.LocalVarDecl], wsf Term, orgCondition Term, perm Term, permExp rt.Option[silver.Exp], invs []*InverseFunctions, singletonArgs rt.Option[[]Term], singletonArgExps rt.Option[[]silver.Exp], tag rt.Option[int], hints []Term, analysisInfos *AnalysisInfosForChunks) *QuantifiedMagicWandChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return QuantifiedMagicWandChunkObj.Apply(id, quantifiedVars, quantifiedVarExps, wsf, orgCondition, finalPerm, permExp, invs, singletonArgs, singletonArgExps, tag, hints)
	}, perm, analysisInfos).(*QuantifiedMagicWandChunk)
}

// CreateMagicWandChunk: override def createMagicWandChunk(...)
func (f *DependencyAnalysisAwareChunkFactory) CreateMagicWandChunk(id *MagicWandIdentifier, bindings rt.Map[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]], args []Term, argsExp rt.Option[[]silver.Exp], snap *MagicWandSnapshot, perm Term, permExp rt.Option[silver.Exp], tag rt.Option[int], analysisInfos *AnalysisInfosForChunks) *MagicWandChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return MagicWandChunkObj.Apply(id, bindings, args, argsExp, snap, finalPerm, permExp, tag)
	}, perm, analysisInfos).(*MagicWandChunk)
}

// CreateBasicMaskHeapChunk: def createBasicMaskHeapChunk(resourceID, resource, mask, heap, analysisInfos): BasicMaskHeapChunk
func (f *DependencyAnalysisAwareChunkFactory) CreateBasicMaskHeapChunk(resourceID ResourceID, resource any, mask Term, heap Term, analysisInfos *AnalysisInfosForChunks) *BasicMaskHeapChunk {
	return BasicMaskHeapChunkObj.Apply(resourceID, resource, mask, heap)
}

// ApplyCondition: def applyCondition(chunk, newCond, newCondExp, analysisInfos): GeneralChunk
func (f *DependencyAnalysisAwareChunkFactory) ApplyCondition(chunk GeneralChunk, newCond Term, newCondExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk {
	return f.decider.RegisterChunk(func(_ Term) GeneralChunk {
		return chunk.ApplyCondition(newCond, newCondExp)
	}, chunk.Perm(), analysisInfos).(GeneralChunk)
}

// PermMinus: def permMinus(chunk: GeneralChunk, newPerm, newPermExp, analysisInfos): GeneralChunk
func (f *DependencyAnalysisAwareChunkFactory) PermMinus(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) GeneralChunk {
	newChunk := f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.PermMinus(finalPerm, newPermExp)
	}, newPerm, analysisInfos.OverrideDependencyType2(silver.InternalObj).ForChunk()).(GeneralChunk)
	// @unused // we need to register the chunk to have a sound analysis
	_ = f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.WithPerm(finalPerm, newPermExp)
	}, newPerm, analysisInfos.ForExhaledChunk())
	return newChunk
}

// PermMinus2: def permMinus(chunk: QuantifiedBasicChunk, newPerm, newPermExp, analysisInfos): QuantifiedBasicChunk
func (f *DependencyAnalysisAwareChunkFactory) PermMinus2(chunk QuantifiedBasicChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) QuantifiedBasicChunk {
	newChunk := f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.PermMinus(finalPerm, newPermExp)
	}, newPerm, analysisInfos.OverrideDependencyType2(silver.InternalObj).ForChunk()).(QuantifiedBasicChunk)
	// @unused // we need to register the chunk to have a sound analysis
	_ = f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.WithPerm(finalPerm, newPermExp)
	}, newPerm, analysisInfos.ForExhaledChunk())
	return newChunk
}

// PermPlus: def permPlus(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk
func (f *DependencyAnalysisAwareChunkFactory) PermPlus(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.PermPlus(finalPerm, newPermExp)
	}, newPerm, analysisInfos).(GeneralChunk)
}

// WithPerm: def withPerm(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk
func (f *DependencyAnalysisAwareChunkFactory) WithPerm(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.WithPerm(finalPerm, newPermExp)
	}, newPerm, analysisInfos).(GeneralChunk)
}

// WithPermNonQuantifiedChunk: def withPermNonQuantifiedChunk(chunk, newPerm, newPermExp, analysisInfos): NonQuantifiedChunk
func (f *DependencyAnalysisAwareChunkFactory) WithPermNonQuantifiedChunk(chunk NonQuantifiedChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) NonQuantifiedChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.WithPerm(finalPerm, newPermExp)
	}, newPerm, analysisInfos).(NonQuantifiedChunk)
}

// PermScale: def permScale(chunk, newPerm, newPermExp, analysisInfos): GeneralChunk
func (f *DependencyAnalysisAwareChunkFactory) PermScale(chunk GeneralChunk, newPerm Term, newPermExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) GeneralChunk {
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return chunk.PermScale(finalPerm, newPermExp)
	}, newPerm, analysisInfos).(GeneralChunk)
}

// Substitute: def substitute(chunk: GeneralChunk, terms, analysisInfos): GeneralChunk
func (f *DependencyAnalysisAwareChunkFactory) Substitute(chunk GeneralChunk, terms rt.Map[Term, Term], analysisInfos *AnalysisInfosForChunks) GeneralChunk {
	newChunk := chunk.Substitute(terms).(GeneralChunk)
	return f.decider.RegisterChunk(func(finalPerm Term) GeneralChunk {
		return newChunk.WithPerm(finalPerm, newChunk.PermExp())
	}, newChunk.Perm(), analysisInfos).(GeneralChunk)
}

// Substitute2: def substitute(chunk: Chunk, terms, analysisInfos): Chunk
func (f *DependencyAnalysisAwareChunkFactory) Substitute2(chunk Chunk, terms rt.Map[Term, Term], analysisInfos *AnalysisInfosForChunks) Chunk {
	switch ch := chunk.(type) {
	case GeneralChunk:
		return f.Substitute(ch, terms, analysisInfos)
	case MaskHeapChunk:
		return ch.Substitute(terms)
	}
	panic(rt.NewMatchError(chunk))
}

// WithSnapshotMap: def withSnapshotMap(chunk: QuantifiedChunk, snap, analysisInfos): QuantifiedChunk
func (f *DependencyAnalysisAwareChunkFactory) WithSnapshotMap(chunk QuantifiedChunk, snap Term, analysisInfos *AnalysisInfosForChunks) QuantifiedChunk {
	return f.decider.RegisterChunk(func(_ Term) GeneralChunk {
		return chunk.WithSnapshotMap(snap)
	}, chunk.Perm(), analysisInfos).(QuantifiedChunk)
}

// WithSnap: def withSnap(chunk: NonQuantifiedChunk, snap, snapExp, analysisInfos): NonQuantifiedChunk
func (f *DependencyAnalysisAwareChunkFactory) WithSnap(chunk NonQuantifiedChunk, snap Term, snapExp rt.Option[silver.Exp], analysisInfos *AnalysisInfosForChunks) NonQuantifiedChunk {
	return f.decider.RegisterChunk(func(_ Term) GeneralChunk {
		return chunk.WithSnap(snap, snapExp)
	}, chunk.Perm(), analysisInfos).(NonQuantifiedChunk)
}
