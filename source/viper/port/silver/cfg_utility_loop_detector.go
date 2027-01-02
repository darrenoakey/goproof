// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/utility/LoopDetector.scala

package silver

import (
	"fmt"
	"math"

	"gobra-direct/viper/rt"
)

// An info used to assign unique identifier to AST nodes.
//
// @param id The id of the node.
type IdInfo struct{ id int; sourceOwner *IdInfo }

func NewIdInfo(id int) *IdInfo {
    result:=&IdInfo{id:id}
    result.sourceOwner=result
    return result
}

func (*IdInfo) Is_Info()                 {}
func (x *IdInfo) Id() int                { return x.id }
func (x *IdInfo) Comment() []string      { return []string{fmt.Sprintf("id = %d", x.id)} }
func (*IdInfo) IsCached() bool           { return false }
func (*IdInfo) ProductPrefix() string    { return "IdInfo" }
func (x *IdInfo) ProductElements() []any { return []any{x.id} }

// An info used to connect the provide loop information to AST nodes.
//
// @param head Contains a loop identifier i iff the node is a loop head of loop i.
// @param loops All loops that the node is contained in.
type LoopInfo struct {
	head  rt.Option[int]
	loops rt.Set[int]
}

func NewLoopInfo(head rt.Option[int], loops rt.Set[int]) *LoopInfo { return &LoopInfo{head, loops} }

func (*LoopInfo) Is_Info()                 {}
func (x *LoopInfo) Head() rt.Option[int]   { return x.head }
func (x *LoopInfo) Loops() rt.Set[int]     { return x.loops }
func (x *LoopInfo) Comment() []string      { return []string{rt.Str(x)} }
func (*LoopInfo) IsCached() bool           { return false }
func (*LoopInfo) ProductPrefix() string    { return "LoopInfo" }
func (x *LoopInfo) ProductElements() []any { return []any{x.head, x.loops} }

// An object that provides a method to detect loops in a control flow graph.
type LoopDetectorT struct{ _ byte }

var LoopDetector = &LoopDetectorT{}

// loopDetectorHeads is loops.getOrElse(block, Set.empty).
func loopDetectorHeads[S, E any](loops rt.Map[Block[S, E], rt.Set[Block[S, E]]], block Block[S, E]) rt.Set[Block[S, E]] {
	return loops.GetOrElse(block, rt.EmptySet[Block[S, E]])
}

// Detects natural loops in a control flow graph and returns a version of the
// control flow graph where the edges entering and leaving loops are marked
// accordingly.
//
// @param cfg The control flow graph.
// @tparam C The type of the control flow graph.
// @tparam S The type of the statements in the control flow graph.
// @tparam E The type of the expressions in the control flow graph.
// @return A control flow graph where the edges entering and leaving loops
//         are marked.
func (x *LoopDetectorT) Detect[C Cfg[S, E], S, E any](cfg C, loops rt.Map[Block[S, E], rt.Set[Block[S, E]]]) C {
	// compute natural loops and merge them with provided loop information
	allLoops, _ := x.naturalLoops[C, S, E](cfg, loops)
	/*
	   allLoops.foldLeft(loops) {
	     case (current, (key, value)) => current.updated(key, current.getOrElse(key, Set.empty) ++ value)
	   }
	*/
	// augment cfg with loop information
	return x.augment[C, S, E](cfg, allLoops)
}

// @param body The ast to analyze. Ensure that:
//             1) The first statement of each if branch is a non-composite statement.
//             2) The first and last statement of each while loop is a non-composite statement.
// @param generateUniqueIds If true, then in the returned AST the info field of each non-composite node in the
//                          returned AST contains a {@link IdInfo} object holding a unique identifier.
// @param computeWrittenVars If true, then a map is returned from loop identifiers to corresponding written variables.
// @return A tuple consisting of:
//         1) An augmented version of the provided AST, where only the info fields are adjusted. For each statement s
//         that is non-composite or a While statement, a LoopInfo object is added to the information field if the
//         following holds:
//         The next non-composite statement of s (or a previous non-composite statement of s) in the AST w.r.t.
//         control flow (i.e., for a goto statement the next non-composite statement would be the corresponding label)
//         is part of a different set of loops than s.
//         Furthermore, unique identifiers may be added dependent on the provided parameters.
//         2) A map from loop identifiers to corresponding written variables (depending on the provided parameters).
//         3) All labels (from the provided AST) that declare invariants but were not detected to be loop heads.
//         The invariants of such labels are not used for verification, i.e., they are silently ignored unless
//         callers report them.
func (x *LoopDetectorT) Detect2(body *Seqn, generateUniqueIds bool, computeWrittenVars bool) (*Seqn, rt.Option[rt.Map[int, []*LocalVar]], []*Label) {
	// extend statements in ast with ids
	id := 0
	withIds := rt.As[*Seqn](body.TransformForceCopy(func(n Node) (Node, bool) {
		switch node := n.(type) {
		case *If, *Seqn:
			return n, true
		case Stmt:
			meta := node.Meta()
			id++
			updated := MakeInfoPair.Apply(NewIdInfo(id), meta.F2)
			return rt.As[Node](node.WithMeta(rt.T3(meta.F1, updated, meta.F3))), true
		}
		return n, true
	}, Traverse.TopDown()))

	// compute cfg and loops
	cfg, syntacticLoops := CfgGenerator.ComputeCfg(withIds, true)
	loops, dominators := x.naturalLoops[*SilverCfg, Stmt, Exp](cfg, syntacticLoops)

	// Upstream merges the loops into the syntactic ones here but discards the result.
	_ = rt.FoldLeft(loops.Entries(), syntacticLoops, func(current rt.Map[SilverBlock, rt.Set[SilverBlock]], kv rt.Tuple2[SilverBlock, rt.Set[SilverBlock]]) rt.Map[SilverBlock, rt.Set[SilverBlock]] {
		return current.Updated(kv.F1, loopDetectorHeads(current, kv.F1).Union(kv.F2))
	})

	// Collect the labels that declare invariants but are not loop heads. Blocks starting with such a label are
	// statement blocks whose invs field is set (see CfgGenerator.finalizeBlock), and the loop heads are exactly
	// the values of the computed loops map. The invariants of the collected labels do not take part in the
	// verification, so callers should report them as ignored.
	loopHeadBlocks := rt.SetOf(rt.FlatMap(loops.Values(), rt.Set[SilverBlock].ToSeq)...)
	ignoredInvariantLabelNames := rt.SetOf(rt.FlattenOptions(rt.Collect(cfg.Blocks(), func(block SilverBlock) (rt.Option[string], bool) {
		b, ok := block.(*StatementBlock[Stmt, Exp])
		if !ok || !b.Invs().IsDefined() || loopHeadBlocks.Contains(block) {
			return rt.None[string](), false
		}
		return rt.CollectFirst(b.Stmts(), func(s Stmt) (string, bool) {
			if label, ok := s.(*Label); ok {
				return label.Name(), true
			}
			return "", false
		}), true
	}))...)
	labelsWithIgnoredInvariants := Node_DeepCollect(body, func(n Node) (*Label, bool) {
		label, ok := n.(*Label)
		return label, ok && ignoredInvariantLabelNames.Contains(label.Name())
	})

	writtenVars := x.writtenVariables(cfg, dominators)

	getId := func(stmt Stmt) rt.Option[int] {
		return Info_GetUniqueInfo[*IdInfo](stmt.Info()).Map((*IdInfo).Id)
	}

	lefts := func(block SilverBlock) []Stmt {
		return rt.Collect(block.Elements(), func(e rt.Either[Stmt, Exp]) (Stmt, bool) {
			if e.IsLeft() {
				return e.LeftGet(), true
			}
			return nil, false
		})
	}

	getFirst := func(block SilverBlock) rt.Option[Stmt] { return rt.HeadOption(lefts(block)) }

	getLast := func(block SilverBlock) rt.Option[Stmt] { return rt.LastOption(lefts(block)) }

	// contract edges such that there are no empty blocks in between blocks
	contractedEdges := rt.FlatMap(cfg.Blocks(), func(block SilverBlock) []SilverEdge {
		var contract func(block SilverBlock, first rt.Option[SilverBlock]) []SilverEdge
		contract = func(block SilverBlock, first rt.Option[SilverBlock]) []SilverEdge {
			if first.Contains(block) {
				return nil
			}
			return rt.FlatMap(cfg.OutEdges(block), func(edge SilverEdge) []SilverEdge {
				next := edge.Target()
				if b, ok := next.(*StatementBlock[Stmt, Exp]); ok && len(b.Stmts()) == 0 {
					return rt.Map1(contract(next, first.OrElse(func() rt.Option[SilverBlock] { return rt.Some(block) })), func(nextEdge SilverEdge) SilverEdge {
						source := edge.Source()
						target := nextEdge.Target()
						return NewUnconditionalEdge(source, target, Kind.Unknown())
					})
				}
				return []SilverEdge{edge}
			})
		}
		return contract(block, rt.None[SilverBlock]())
	})

	// maps blocks to ids
	ids := rt.FoldLeft(cfg.Blocks(), rt.EmptyMap[SilverBlock, int](), func(map_ rt.Map[SilverBlock, int], block SilverBlock) rt.Map[SilverBlock, int] {
		if b, ok := block.(*SilverLoopHeadBlock); ok {
			if id, ok := b.LoopId().Unpack(); ok {
				return map_.Updated(block, id)
			}
		}
		if id, ok := getFirst(block).FlatMap(getId).Unpack(); ok {
			return map_.Updated(block, id)
		}
		return map_
	})

	// associate written variables with block id
	loopToWrittenVars := rt.None[rt.Map[int, []*LocalVar]]()
	if computeWrittenVars {
		loopToWrittenVars = rt.Some(rt.FoldLeft(writtenVars.Entries(), rt.EmptyMap[int, []*LocalVar](),
			func(map_ rt.Map[int, []*LocalVar], e rt.Tuple2[SilverBlock, []*LocalVar]) rt.Map[int, []*LocalVar] {
				return map_.Updated(ids.Get(e.F1).Get(), rt.Distinct(e.F2))
			}))
	}

	// compute loop information
	infos := rt.FoldLeft(contractedEdges, rt.EmptyMap[int, *LoopInfo](), func(map_ rt.Map[int, *LoopInfo], edge SilverEdge) rt.Map[int, *LoopInfo] {
		sourceHeads := loopDetectorHeads(loops, edge.Source()).Map(ids.Apply)
		targetHeads := loopDetectorHeads(loops, edge.Target()).Map(ids.Apply)
		// loops that are exited via edge
		outHeads := sourceHeads.Diff(targetHeads)
		// loops that are entered via edge
		inHeads := targetHeads.Diff(sourceHeads)
		if outHeads.IsEmpty() && inHeads.IsEmpty() {
			return map_
		}
		// at least one loop is entered or exited
		// update before info
		before := getLast(edge.Source()).FlatMap(getId)
		map2 := map_
		if id, ok := before.Unpack(); ok {
			head := before.FlatMap(func(id int) rt.Option[int] { return map_.Get(id).FlatMap((*LoopInfo).Head) })
			map2 = map_.Updated(id, NewLoopInfo(head, sourceHeads))
		}
		// update after info
		var after rt.Option[int]
		block := edge.Target()
		if lb, ok := block.(*SilverLoopHeadBlock); ok {
			after = lb.LoopId()
		} else if sb, ok := block.(*StatementBlock[Stmt, Exp]); ok && sb.LoopId().IsDefined() {
			after = sb.LoopId().Get()
		} else {
			after = getFirst(block).FlatMap(getId)
		}
		map3 := map2
		if id, ok := after.Unpack(); ok {
			head := rt.None[int]()
			if inHeads.NonEmpty() {
				head = after
			}
			map3 = map2.Updated(id, NewLoopInfo(head, targetHeads))
		}
		// return updated map
		return map3
	})

	// extend ast with loop information
	withInfo := rt.As[*Seqn](withIds.TransformForceCopy(func(n Node) (Node, bool) {
		if _, ok := n.(Infoed); !ok {
			return n, true
		}
		meta := n.Meta()
		info := meta.F2
		idInfo, ok := Info_GetUniqueInfo[*IdInfo](info).Unpack()
		if !ok {
			return n, true
		}
		// keep unique ids, if requested by caller
		removed := info
		if !generateUniqueIds {
			removed = Info_RemoveUniqueInfo[*IdInfo](info)
		}
		var loopInfo Info = NoInfo
		if l, ok := infos.Lookup(idInfo.Id()); ok {
			loopInfo = l
		}
		updated := MakeInfoPair.Apply(removed, loopInfo)
		return rt.As[Node](n.WithMeta(rt.T3(meta.F1, updated, meta.F3))), true
	}, Traverse.TopDown()))

	// return updated method
	return withInfo, loopToWrittenVars, labelsWithIgnoredInvariants
}

func (x *LoopDetectorT) naturalLoops[C Cfg[S, E], S, E any](cfg C, loops rt.Map[Block[S, E], rt.Set[Block[S, E]]]) (rt.Map[Block[S, E], rt.Set[Block[S, E]]], *Dominators[S, E]) {
	// check whether the control flow graph is reducible
	dominators := NewDominators[S, E](cfg)
	if !x.IsReducible2[S, E](cfg, dominators) {
		panic(rt.NewIllegalArgumentException("Control flow graph is not reducible."))
	}

	// populate map that maps each block to the set of loop heads corresponding to all loops that contain the block
	resultMap := rt.FoldLeft(rt.Filter(cfg.Edges(), dominators.IsBackedge), loops,
		func(current rt.Map[Block[S, E], rt.Set[Block[S, E]]], edge Edge[S, E]) rt.Map[Block[S, E], rt.Set[Block[S, E]]] {
			head := edge.Target()
			return rt.FoldLeft(x.CollectBlocks[S, E](cfg, edge).ToSeq(), current,
				func(c rt.Map[Block[S, E], rt.Set[Block[S, E]]], block Block[S, E]) rt.Map[Block[S, E], rt.Set[Block[S, E]]] {
					existing := loopDetectorHeads(c, block)
					return c.Updated(block, existing.Plus(head))
				})
		})
	return resultMap, dominators
}

func (x *LoopDetectorT) writtenVariables(cfg *SilverCfg, dominators *Dominators[Stmt, Exp]) rt.Map[SilverBlock, []*LocalVar] {
	return rt.FoldLeft(rt.Filter(cfg.Edges(), dominators.IsBackedge), rt.EmptyMap[SilverBlock, []*LocalVar](),
		func(current rt.Map[SilverBlock, []*LocalVar], edge SilverEdge) rt.Map[SilverBlock, []*LocalVar] {
			head := edge.Target()
			return rt.FoldLeft(x.CollectBlocks[Stmt, Exp](cfg, edge).ToSeq(), current,
				func(c rt.Map[SilverBlock, []*LocalVar], block SilverBlock) rt.Map[SilverBlock, []*LocalVar] {
					written := rt.FlatMap(block.Elements(), func(e rt.Either[Stmt, Exp]) []*LocalVar {
						if e.IsLeft() {
							return e.LeftGet().WrittenVars()
						}
						return nil
					})
					existing := c.GetOrElse(head, func() []*LocalVar { return nil })
					return c.Updated(head, rt.Concat(existing, written))
				})
		})
}

func (*LoopDetectorT) augment[C Cfg[S, E], S, E any](cfg C, loops rt.Map[Block[S, E], rt.Set[Block[S, E]]]) C {
	queue := rt.NewBuffer[Block[S, E]]()
	heads := rt.NewMutMap[Block[S, E], Block[S, E]]()
	// we use linked hash sets to preserve the insertion order of blocks and
	// edges since we want the result of the loop detector to be deterministic
	blocks := rt.NewMutSet[Block[S, E]]()
	edges := rt.NewMutSet[Edge[S, E]]()

	entry := cfg.Entry()
	exit := cfg.Exit()

	queue.Append(entry)
	blocks.Add(entry)

	for queue.NonEmpty() {
		// Note: In case a block has been turned into a loop head, this is still
		// the original block.
		block := queue.Dequeue()
		for _, edge := range cfg.OutEdges(block) {
			sourceHeads := loopDetectorHeads(loops, edge.Source())
			targetHeads := loopDetectorHeads(loops, edge.Target())
			out := sourceHeads.Diff(targetHeads).Len()
			in := targetHeads.Diff(sourceHeads).Len()
			mid := max(out+in-1, 0)
			// get source
			first := heads.GetOrElse(edge.Source(), edge.Source)
			// turn target into loop head if edge is an in-edge
			var last Block[S, E]
			if 0 < in && out == 0 {
				switch target := edge.Target().(type) {
				case *LoopHeadBlock[S, E]:
					last = target
				case *StatementBlock[S, E]:
					stmts := target.Stmts()
					loopId := rt.None[int]()
					if stmt, ok := any(rt.Head(stmts)).(Stmt); ok {
						loopId = Info_GetUniqueInfo[*IdInfo](stmt.Info()).Map((*IdInfo).Id)
					}
					var head Block[S, E] = LoopHeadBlockObj.Apply(target.Invs().GetOrElse(func() []E { return nil }), stmts, loopId)
					heads.Put(target, head)
					last = head
				default: // We don't expect this to happen.
					panic(rt.NewNotImplementedError("an implementation is missing"))
				}
			} else {
				last = heads.GetOrElse(edge.Target(), edge.Target)
			}

			if mid == 0 {
				// update edge
				kind := Kind.Normal()
				if out > 0 {
					kind = Kind.Out()
				} else if in > 0 {
					kind = Kind.In()
				}
				var updated Edge[S, E]
				switch e := edge.(type) {
				case *UnconditionalEdge[S, E]:
					updated = NewUnconditionalEdge(first, last, kind)
				case *ConditionalEdge[S, E]:
					updated = NewConditionalEdge(e.Condition(), first, last, kind)
				default:
					panic(rt.NewMatchError(edge))
				}
				edges.Add(updated)
			} else {
				// set source and condition for the first edge
				source := first
				condition := rt.None[E]()
				if e, ok := edge.(*ConditionalEdge[S, E]); ok {
					condition = rt.Some(e.Condition())
				}
				// create edges and intermediate blocks
				for index := 0; index <= mid; index++ {
					// set target and kind of current edge
					target := last
					if index != mid {
						if index < in {
							target = LoopHeadBlockObj.Apply[S, E](nil, nil, rt.None[int]())
						} else {
							target = StatementBlockObj.Apply[S, E](nil)
						}
						blocks.Add(target)
					}
					if index >= out {
						// Upstream writes `Kind.asInstanceOf` without a type argument, i.e.
						// asInstanceOf[Nothing], which always throws.
						panic(rt.NewClassCastException("viper.silver.cfg.Kind$ cannot be cast to scala.runtime.Nothing$"))
					}
					kind := Kind.Out()
					// create current edge
					var current Edge[S, E]
					if c, ok := condition.Unpack(); ok {
						current = NewConditionalEdge(c, source, target, kind)
					} else {
						current = NewUnconditionalEdge(source, target, kind)
					}
					edges.Add(current)
					// set source and condition for the next edge
					source = target
					condition = rt.None[E]()
				}
			}
			if !blocks.Contains(last) {
				queue.Append(edge.Target())
				blocks.Add(last)
			}
		}
	}

	return rt.As[C](cfg.Copy(blocks.ToSeq(), edges.ToSeq(), entry, exit))
}

func (x *LoopDetectorT) IsReducible[S, E any](cfg Cfg[S, E]) bool {
	return x.IsReducible2(cfg, DominatorsObj.Apply(cfg))
}

func (*LoopDetectorT) IsReducible2[S, E any](cfg Cfg[S, E], dominators *Dominators[S, E]) bool {
	type state = rt.Tuple3[int, int, bool]
	n := len(cfg.Blocks())
	indices := rt.NewMutMap[Block[S, E], int]()
	low := rt.Range(0, n)

	var dfs func(block Block[S, E], index int) (int, bool)
	dfs = func(block Block[S, E], index int) (int, bool) {
		indices.Put(block, index)
		edges := cfg.OutEdges(block)
		last := rt.FoldLeft(edges, rt.T3(index, index, true), func(acc state, edge Edge[S, E]) state {
			currentIndex, currentLow, currentReducible := acc.F1, acc.F2, acc.F3
			successor := edge.Target()
			if !currentReducible || dominators.IsBackedge(edge) {
				return acc
			} else if indices.Contains(successor) {
				successorIndex := indices.Apply(successor)
				successorLow := low[successorIndex]
				nextLow := min(currentLow, successorLow)
				return rt.T3(currentIndex, nextLow, currentReducible)
			}
			successorIndex := currentIndex + 1
			nextIndex, successorReducible := dfs(successor, successorIndex)
			nextLow := min(currentLow, low[successorIndex])
			nextReducible := currentReducible && successorReducible
			low[successorIndex] = math.MaxInt32
			return rt.T3(nextIndex, nextLow, nextReducible)
		})
		lastIndex, lastLow, lastReducible := last.F1, last.F2, last.F3
		reducible := index <= lastLow
		return lastIndex, lastReducible && reducible
	}

	_, reducible := dfs(cfg.Entry(), 0)
	return reducible
}

// Returns the set of edges belonging to the part of an natural loop in the
// given control flow graph defined by the given backedge.
//
// @param cfg      The cfg.
// @param backedge The backedge.
// @tparam S The type of the statements in the control flow graph.
// @tparam E The type of the expressions in the control flow graph.
// @return The set of edges belonging to the part of an natural loop in the
//         given control flow graph defined by the given backedge.
func (*LoopDetectorT) CollectBlocks[S, E any](cfg Cfg[S, E], backedge Edge[S, E]) rt.Set[Block[S, E]] {
	// initialize
	result := rt.NewMutSet[Block[S, E]]()
	stack := rt.NewBuffer[Block[S, E]]()

	head := backedge.Target()
	first := backedge.Source()

	stack.Push(first)
	result.Add(first)

	// collect all blocks belonging to the loop
	for stack.NonEmpty() {
		current := stack.Pop()
		if !rt.Equal(current, head) {
			for _, predecessor := range cfg.Predecessors(current) {
				if !result.Contains(predecessor) {
					stack.Push(predecessor)
					result.Add(predecessor)
				}
			}
		}
	}

	// return result
	return result.ToSet()
}
