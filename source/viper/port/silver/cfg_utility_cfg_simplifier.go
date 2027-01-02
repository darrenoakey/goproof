// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/utility/CfgSimplifier.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// An object that provides a method to simplify a control flow graph.
type CfgSimplifierT struct{ _ byte }

var CfgSimplifier = &CfgSimplifierT{}

// Removes all blocks from the control flow graph that are not reachable from
// the entry block.
//
// @param cfg The control flow graph.
// @tparam C The type of the control flow graph.
// @tparam S The type of the statements in the control flow graph.
// @tparam E The type of the expressions in the control flow graph.
// @return The control flow graph after the unreachable blocks were pruned.
func (*CfgSimplifierT) PruneUnreachable[C Cfg[S, E], S, E any](cfg C) C {
	entry := cfg.Entry()
	exit := cfg.Exit()

	queue := rt.NewBuffer[Block[S, E]]()
	// we use linked hash sets to preserve the insertion order of blocks and
	// edges since we want the result of the simplifier to be deterministic
	blocks := rt.NewMutSet[Block[S, E]]()
	edges := rt.NewMutSet[Edge[S, E]]()

	queue.Append(entry)
	blocks.Add(entry)

	for queue.NonEmpty() {
		block := queue.Dequeue()
		for _, edge := range cfg.OutEdges(block) {
			edges.Add(edge)
			target := edge.Target()
			if !blocks.Contains(target) {
				queue.Append(target)
				blocks.Add(target)
			}
		}
	}

	newExit := exit.Filter(blocks.Contains)
	return rt.As[C](cfg.Copy(blocks.ToSeq(), edges.ToSeq(), entry, newExit))
}

// Simplifies the given control flow graph.
//
// Assumptions:
// The exit block has no outgoing edges.
//
// @param cfg The control flow graph to simplify.
// @return The simplified control flow graph.
func (*CfgSimplifierT) Simplify[C Cfg[S, E], S, E any](cfg C) C {
	entry := cfg.Entry()
	exit := cfg.Exit()

	queue := rt.NewBuffer[Edge[S, E]]()
	visited := rt.NewMutSet[Block[S, E]]()
	// we use linked hash sets to preserve the insertion order of blocks and
	// edges since we want the result of the simplifier to be deterministic
	blocks := rt.NewMutSet[Block[S, E]]()
	edges := rt.NewMutSet[Edge[S, E]]()

	enqueueEdge := func(edge Edge[S, E]) {
		target := edge.Target()
		if visited.Contains(target) {
			edges.Add(edge)
		} else {
			queue.Append(edge)
			visited.Add(target)
		}
	}

	enqueueBlock := func(block Block[S, E]) {
		blocks.Add(block)
		rt.Foreach(cfg.OutEdges(block), enqueueEdge)
	}

	enqueueBlock(entry)

	for queue.NonEmpty() {
		edge := queue.Dequeue()
		block := edge.Target()

		// do not join edges unless one of the cases below applies
		joined := rt.None[Edge[S, E]]()
		if b, ok := block.(*StatementBlock[S, E]); ok && len(b.Stmts()) == 0 {
			// compute an optional in [out] edge that is defined iff there is exactly one in [out] edge
			outEdges := cfg.OutEdges(block)
			in := rt.None[Edge[S, E]]()
			if len(cfg.InEdges(block)) == 1 {
				in = rt.Some(edge)
			}
			out := rt.None[Edge[S, E]]()
			if len(outEdges) == 1 {
				out = rt.HeadOption(outEdges)
			}
			// try to join the in and out edge
			joined = cfgSimplifierJoin(in, out)
		}

		if e, ok := joined.Unpack(); ok {
			enqueueEdge(e)
		} else {
			edges.Add(edge)
			enqueueBlock(block)
		}
	}

	newExit := exit.Filter(blocks.Contains)
	return rt.As[C](cfg.Copy(blocks.ToSeq(), edges.ToSeq(), entry, newExit))
}

// cfgSimplifierJoin is the `(in, out) match` of simplify, with the cases in upstream order.
func cfgSimplifierJoin[S, E any](in rt.Option[Edge[S, E]], out rt.Option[Edge[S, E]]) rt.Option[Edge[S, E]] {
	if in.IsDefined() && out.IsDefined() {
		inUncond, inIsUncond := in.Get().(*UnconditionalEdge[S, E])
		inCond, inIsCond := in.Get().(*ConditionalEdge[S, E])
		outUncond, outIsUncond := out.Get().(*UnconditionalEdge[S, E])
		outCond, outIsCond := out.Get().(*ConditionalEdge[S, E])
		switch {
		case inIsUncond && inUncond.Kind() == Kind.Normal() && outIsUncond:
			return rt.Some[Edge[S, E]](NewUnconditionalEdge(inUncond.Source(), outUncond.Target(), outUncond.Kind()))
		case inIsUncond && outIsUncond && outUncond.Kind() == Kind.Normal():
			return rt.Some[Edge[S, E]](NewUnconditionalEdge(inUncond.Source(), outUncond.Target(), inUncond.Kind()))
		case inIsCond && inCond.Kind() == Kind.Normal() && outIsUncond:
			return rt.Some[Edge[S, E]](NewConditionalEdge(inCond.Condition(), inCond.Source(), outUncond.Target(), outUncond.Kind()))
		case inIsCond && outIsUncond && outUncond.Kind() == Kind.Normal():
			return rt.Some[Edge[S, E]](NewConditionalEdge(inCond.Condition(), inCond.Source(), outUncond.Target(), inCond.Kind()))
		case inIsUncond && inUncond.Kind() == Kind.Normal() && outIsCond:
			return rt.Some[Edge[S, E]](NewConditionalEdge(outCond.Condition(), inUncond.Source(), outCond.Target(), outCond.Kind()))
		case inIsUncond && outIsCond && outCond.Kind() == Kind.Normal():
			return rt.Some[Edge[S, E]](NewConditionalEdge(outCond.Condition(), inUncond.Source(), outCond.Target(), inUncond.Kind()))
		}
	}
	return rt.None[Edge[S, E]]()
}
