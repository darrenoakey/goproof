// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/Cfg.scala

package silver

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
)

// A control flow graph.
//
// The control flow graph is immutable. To overcome the inherent difficulties
// of initializing immutable cyclic data structures the basic blocks do not
// store the list of their predecessors and successors directly. First the
// basic blocks are created. After that the edges that connect two basic blocks
// each are created. The final control flow graph then offers methods to query
// the predecessors, successors, etc. of the basic blocks.
//
// The control flow graph is parametric with respect to the statements and
// expressions so that it can be reused more easily.
//
// @tparam S The type of the statements.
// @tparam E The type of the expressions.
type Cfg[S, E any] interface {
	Is_Cfg()
	// The list of blocks of the control flow graph.
	Blocks() []Block[S, E]
	// The list of edges of the control flow graph.
	Edges() []Edge[S, E]
	// The unique entry block of the control flow graph.
	Entry() Block[S, E]
	// The unique exit block of the control flow graph.
	//
	// The exit block is optional since it can be removed in cases where it is
	// not reachable.
	Exit() rt.Option[Block[S, E]]
	// Returns the list of ingoing edges of the given block.
	//
	// @param block The block.
	// @return The list of ingoing edges.
	InEdges(block Block[S, E]) []Edge[S, E]
	// Returns the list of outgoing edges of the given block.
	//
	// @param block The block.
	// @return The list of outgoing edges.
	OutEdges(block Block[S, E]) []Edge[S, E]
	// Returns the list of predecessors of the given block.
	//
	// @param block The block.
	// @return The list of predecessors.
	Predecessors(block Block[S, E]) []Block[S, E]
	// Returns the list of successors of the given block.
	//
	// @param block The block.
	// @return Te list of successors.
	Successors(block Block[S, E]) []Block[S, E]
	Copy(blocks []Block[S, E], edges []Edge[S, E], entry Block[S, E], exit rt.Option[Block[S, E]]) Cfg[S, E]
	// Returns a DOT representation of the control flow graph that can be
	// visualized using tools such as Graphviz.
	//
	// @return A DOT representation of the CFG.
	ToDot() string
}

type CfgBase[S, E any] struct {
 sourceCfgHeld bool
	rt.SelfHolder
	// The map mapping blocks to the set of its ingoing edges.
	inEdgesMap rt.Map[int, []Edge[S, E]]
	// The map mapping blocks to the set of its outgoing edges.
	outEdgesMap rt.Map[int, []Edge[S, E]]
}

// InitCfg is the trait body; InitSelf must have been called and the edges set.
func (b *CfgBase[S, E]) InitCfg() {
 if b.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG raw base operation held"})}
	edges := b.this().Edges()
	b.inEdgesMap = rt.GroupBy(edges, func(e Edge[S, E]) int { return e.Target().Id() })
	b.outEdgesMap = rt.GroupBy(edges, func(e Edge[S, E]) int { return e.Source().Id() })
}

func (b *CfgBase[S, E]) this() Cfg[S, E] { return b.Self().(Cfg[S, E]) }

func (*CfgBase[S, E]) Is_Cfg() {}
func (b *CfgBase[S, E]) InEdges(block Block[S, E]) []Edge[S, E] {
 if b.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG raw base operation held"})}
	return b.inEdgesMap.GetOrElse(block.Id(), func() []Edge[S, E] { return nil })
}
func (b *CfgBase[S, E]) OutEdges(block Block[S, E]) []Edge[S, E] {
 if b.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG raw base operation held"})}
	return b.outEdgesMap.GetOrElse(block.Id(), func() []Edge[S, E] { return nil })
}
func (b *CfgBase[S, E]) Predecessors(block Block[S, E]) []Block[S, E] {
 if b.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG raw base operation held"})}
	return rt.Map1(b.this().InEdges(block), Edge[S, E].Source)
}
func (b *CfgBase[S, E]) Successors(block Block[S, E]) []Block[S, E] {
 if b.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG raw base operation held"})}
	return rt.Map1(b.this().OutEdges(block), Edge[S, E].Target)
}

// Maps the given functions across the statements and expressions,
// respectively, of the control flow graph.
//
// @param stmtMap The statement mapping function.
// @param expMap  The expression mapping function.
// @tparam C  The type of the resulting control flow graph.
// @tparam S2 The return type of the statement mapping function.
// @tparam E2 The return type of the expression mapping function.
// @return The resulting control flow graph.
func Cfg_Map[C Cfg[S2, E2], S2, E2, S, E any](self Cfg[S, E], factory C, stmtMap func(S) []S2, expMap func(E) E2) C {
	// map all blocks and create map mapping from old to new blocks
	blockMap := rt.MapOf(rt.Map1(self.Blocks(), func(block Block[S, E]) rt.Tuple2[Block[S, E], Block[S2, E2]] {
		var mapped Block[S2, E2]
		switch x := block.(type) {
		case *StatementBlock[S, E]:
			mapped = StatementBlockObj.Apply[S2, E2](rt.FlatMap(x.Stmts(), stmtMap))
		case *PreconditionBlock[S, E]:
			mapped = PreconditionBlockObj.Apply[S2, E2](rt.Map1(x.Pres(), expMap))
		case *PostconditionBlock[S, E]:
			mapped = PostconditionBlockObj.Apply[S2, E2](rt.Map1(x.Posts(), expMap))
		case *LoopHeadBlock[S, E]:
			mapped = LoopHeadBlockObj.Apply[S2, E2](rt.Map1(x.Invs(), expMap), rt.FlatMap(x.Stmts(), stmtMap), x.LoopId())
		default:
			panic(rt.NewMatchError(block))
		}
		return rt.T2(block, mapped)
	})...)
	// extract list of mapped blocks
	blocks := blockMap.Values()
	// map all edges
	edges := rt.Map1(self.Edges(), func(edge Edge[S, E]) Edge[S2, E2] {
		mappedSource := blockMap.Apply(edge.Source())
		mappedTarget := blockMap.Apply(edge.Target())
		switch x := edge.(type) {
		case *UnconditionalEdge[S, E]:
			return NewUnconditionalEdge[S2, E2](mappedSource, mappedTarget, x.Kind())
		case *ConditionalEdge[S, E]:
			return NewConditionalEdge[S2, E2](expMap(x.Condition()), mappedSource, mappedTarget, x.Kind())
		}
		panic(rt.NewMatchError(edge))
	})

	// get mapped entry and exit block
	entry := blockMap.Apply(self.Entry())
	exit := self.Exit().Map(blockMap.Apply)

	return rt.As[C](factory.Copy(blocks, edges, entry, exit))
}

func (b *CfgBase[S, E]) ToDot() string {
 if b.sourceCfgHeld{panic(SourceAnnotationInfoUnavailable{Stage:"source CFG raw base operation held"})}
	self := b.this()
	// escapes special characters
	escape := func(str string) string {
		str = strings.ReplaceAll(str, "<", "\\<")
		str = strings.ReplaceAll(str, ">", "\\>")
		return strings.ReplaceAll(str, "|", "\\|")
	}
	stmtStr := func(s S) string { return escape(rt.Str(s)) }
	expStr := func(e E) string { return escape(rt.Str(e)) }

	label := func(block Block[S, E]) string {
		switch x := block.(type) {
		case *StatementBlock[S, E]:
			return rt.Str(block) + "|" + rt.MkString(rt.Map1(x.Stmts(), stmtStr), "", "|", "")
		case *PreconditionBlock[S, E]:
			return rt.Str(block) + "|" + rt.MkString(rt.Map1(x.Pres(), expStr), "", "|", "")
		case *PostconditionBlock[S, E]:
			return rt.Str(block) + "|" + rt.MkString(rt.Map1(x.Posts(), expStr), "", "|", "")
		case *LoopHeadBlock[S, E]:
			return rt.Str(block) + "|" + rt.MkString(rt.Map1(x.Invs(), func(inv E) string { return "invariant " + expStr(inv) }), "", "|", "") +
				"|" + rt.MkString(rt.Map1(x.Stmts(), stmtStr), "", "|", "")
		}
		panic(rt.NewMatchError(block))
	}

	var blockStr strings.Builder
	var edgeStr strings.Builder

	style := func(block Block[S, E]) string {
		if rt.Equal(block, self.Entry()) {
			return "style=\"filled\", fillcolor=\"palegreen\""
		}
		if rt.Equal(block, self.Exit()) { // as upstream, this compares a block with an Option and never holds
			return "style=\"filled\", fillcolor=\"paleturquoise\""
		}
		return ""
	}

	// returns the name used for a basic block
	id := func(block Block[S, E]) string { return fmt.Sprintf("BB%d", block.Id()) }

	// helper function that recursively processes all blocks
	processBlocks := func(blocks []Block[S, E]) {
		for _, block := range blocks {
			blockStr.WriteString("  " + id(block) + " [\n")
			blockStr.WriteString("    shape=\"record\"\n")
			blockStr.WriteString("    " + style(block) + "\n")
			blockStr.WriteString("    label=\"" + label(block) + "\"\n")
			blockStr.WriteString("  ];\n")
		}
	}

	// helper function that processes edges
	processEdges := func(edges []Edge[S, E]) {
		for _, edge := range edges {
			suffix := rt.None[string]()
			switch edge.Kind() {
			case Kind.In():
				suffix = rt.Some("(in)")
			case Kind.Out():
				suffix = rt.Some("(out)")
			case Kind.Unknown():
				suffix = rt.Some("(??)")
			}
			var label rt.Option[string]
			switch x := edge.(type) {
			case *UnconditionalEdge[S, E]:
				label = suffix
			case *ConditionalEdge[S, E]:
				if suffix.IsDefined() {
					label = rt.Some(expStr(x.Condition()) + " " + suffix.Get())
				} else {
					label = rt.Some(expStr(x.Condition()))
				}
			default:
				panic(rt.NewMatchError(edge))
			}
			edgeStr.WriteString("  " + id(edge.Source()) + " -> " + id(edge.Target()) +
				label.Map(func(l string) string { return " [label=\"" + l + "\"]" }).GetOrElse(func() string { return "" }) + ";\n")
		}
	}

	processBlocks(self.Blocks())
	processEdges(self.Edges())

	var dot strings.Builder

	dot.WriteString("digraph {\n")
	dot.WriteString("  graph[rankdir=LR]")
	dot.WriteString(blockStr.String())
	dot.WriteString(edgeStr.String())
	dot.WriteString("}\n")

	return dot.String()
}
