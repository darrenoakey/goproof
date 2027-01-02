// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/smoke/SmokeDetectionPlugin.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
)

// SmokeDetectionPlugin is the class SmokeDetectionPlugin(reporter, logger, config, fp: FastParser) extends SilverPlugin with ParserPluginTemplate.
type SmokeDetectionPlugin struct {
	SilverPluginBase
	ParserPluginTemplateBase
	fp *FastParser
}

func NewSmokeDetectionPlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *SmokeDetectionPlugin {
	x := &SmokeDetectionPlugin{fp: fp}
	x.InitSelf(x)
	return x
}
func (x *SmokeDetectionPlugin) Fp() *FastParser { return x.fp }

// Unreachable is def unreachable[$: P]: P[PUnreachable] = P(P(PUnreachableKeyword) map PUnreachable.apply).pos: parser for `unreachable` statements.
func (x *SmokeDetectionPlugin) Unreachable() fastparse.P[*PUnreachable] {
	b := x.fp.Base()
	return b.pos(fastparse.Def("unreachable", func() fastparse.P[PosFunc[*PUnreachable]] {
		return fastparse.Map(
			fastparse.Def("unreachable", func() fastparse.P[*PReserved] { return b.reservedKw(PUnreachableKeyword) }),
			func(k *PReserved) PosFunc[*PUnreachable] {
				return func(pos Pos) *PUnreachable { return NewPUnreachable(k, pos) }
			})
	}))
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String: add `unreachable` to the parser.
func (x *SmokeDetectionPlugin) BeforeParse(input string, isImported bool) string {
	// Add new keyword
	x.fp.ParserExtension().AddNewKeywords(rt.SetOf[PKeyword](PUnreachableKeyword))
	// Add new parser to the precondition
	x.fp.ParserExtension().AddNewStmtAtEnd(fastparse.Map(x.Unreachable(), func(s *PUnreachable) PStmt { return s }))
	return input
}

// BeforeVerify is override def beforeVerify(input: Program): Program.
func (x *SmokeDetectionPlugin) BeforeVerify(input *Program) *Program {
	refuteId := 0

	// Add `refute false` at end of each method body
	transformedMethods := rt.Map1(input.Methods(), func(method *Method) *Method {
		var bodyWithRefute rt.Option[*Seqn]
		if method.Body().IsDefined() {
			bodyWithRefute = rt.Some(NewSeqn([]Stmt{method.Body().Get(), x.refuteFalse(method.Pos(), refuteId)}, nil, method.Pos(), NoInfo, NoTrafos))
		}
		return NewMethod(method.Name(), rt.CastSeq[*LocalVarDecl](method.FormalArgs()), method.FormalReturns(), method.Pres(), method.Posts(), bodyWithRefute, method.Pos(), method.Info(), method.ErrT())
	})

	// Add `refute false` after each inhale, at end of each loop body, at end of each if/else branch and before each goto
	methodsWithRefutes := rt.Map1(transformedMethods, func(method *Method) *Method {
		return ViperStrategyObj.Slim(func(n Node) (Node, bool) {
			switch v := n.(type) {
			case *Inhale:
				if Info_GetUniqueInfo[*SynthesizedT](v.Info()).IsEmpty() {
					refuteId++
					return x.appendRefuteFalse(NewInhale(v.Exp(), v.Pos(), Synthesized, NoTrafos), v.Pos(), refuteId), true
				}
			case *While:
				refuteId++
				return NewWhile(v.Cond(), v.Invs(), x.appendRefuteFalse(v.Body(), v.Body().Pos(), refuteId), v.Pos(), NoInfo, NoTrafos), true
			case *If:
				thnWithRefute := v.Thn()
				elsWithRefute := v.Els()
				if len(v.Thn().Ss()) > 0 {
					refuteId++
					thnWithRefute = x.appendRefuteFalse(v.Thn(), v.Thn().Pos(), refuteId)
				}
				if len(v.Els().Ss()) > 0 {
					refuteId++
					elsWithRefute = x.appendRefuteFalse(v.Els(), v.Els().Pos(), refuteId)
				}
				return NewIf(v.Cond(), thnWithRefute, elsWithRefute, v.Pos(), NoInfo, NoTrafos), true
			case *Goto:
				if Info_GetUniqueInfo[*SynthesizedT](v.Info()).IsEmpty() {
					refuteId++
					return NewSeqn([]Stmt{x.refuteFalse(v.Pos(), refuteId), NewGoto(v.Target(), v.Pos(), Synthesized, NoTrafos)}, nil, v.Pos(), NoInfo, NoTrafos), true
				}
			}
			return n, false
		}, Traverse.TopDown()).Execute(method).(*Method)
	})

	// Remove all `refute false` statements which are inside of control-flow branch marked as unreachable
	methodsWithoutUnreachableRefutes := rt.Map1(methodsWithRefutes, func(method *Method) *Method {
		cfg := method.ToCfg(false, true)
		result := x.collectRefutesToKeep(cfg)
		return ViperStrategyObj.Slim(func(n Node) (Node, bool) {
			switch v := n.(type) {
			case *Refute:
				info := Info_GetUniqueInfo[*SmokeDetectionInfo](v.Info())
				if info.IsDefined() && !rt.Contains(result.F1, info.Get().Id()) && rt.Contains(result.F2, info.Get().Id()) {
					// not marked reachable, actually considered when traversing CFG: remove refute statement
					return NewSeqn(nil, nil, v.Pos(), NoInfo, NoTrafos), true
				}
				return v, true
			case *Unreachable:
				return NewSeqn(nil, nil, v.Pos(), NoInfo, NoTrafos), true
			}
			return n, false
		}, Traverse.TopDown()).Execute(method).(*Method)
	})

	return NewProgram(input.Domains(), input.Fields(), input.Functions(), input.Predicates(), methodsWithoutUnreachableRefutes, input.Extensions(), input.Pos(), input.Info(), input.ErrT())
}

// appendRefuteFalse is private def appendRefuteFalse(stmt: Stmt, pos: Position, refuteId: Int): Seqn:
// construct a Seqn consisting of `stmt` followed by a `refute false` statement with position `pos`.
// The Refute instance will have the ID `refuteId`.
//
// @param stmt     the statement at the beginning of the sequence
// @param pos      the position of the resulting Seqn instance
// @param refuteId the ID of the `refute false` statement at the end of the sequence
// @return a Seqn instance consisting of `stmt` and a `refute false` statement
func (x *SmokeDetectionPlugin) appendRefuteFalse(stmt Stmt, pos Position, refuteId int) *Seqn {
	return NewSeqn([]Stmt{stmt, x.refuteFalse(pos, refuteId)}, nil, pos, NoInfo, NoTrafos)
}

// refuteFalse is private def refuteFalse(pos: Position, id: Int): Refute:
// construct a `refute false` statement with position `pos` and ID `id`.
//
// @param pos the position of the resulting Refute instance
// @param id  the ID of the `refute false` statement
// @return a Refute instance with with the `exp` set to `false` and the given position and ID
func (x *SmokeDetectionPlugin) refuteFalse(pos Position, id int) *Refute {
	return NewRefute(NewFalseLit(pos, NoInfo, NoTrafos), pos, NewSmokeDetectionInfo(id), NoTrafos)
}

// collectRefutesToKeep is private def collectRefutesToKeep(cfg: SilverCfg): (List[Int], List[Int]):
// construct a list of the IDs of all `refute false` statements that are not marked unreachable.
//
// @param cfg the control-flow graph of a method
// @return a list of the IDs of the reachable `refute false` statements and a list of the IDs of the `refute false`
// statements that were encountered when traversing the control-flow graph
func (x *SmokeDetectionPlugin) collectRefutesToKeep(cfg *SilverCfg) rt.Tuple2[[]int, []int] {
	var seen []SilverBlock // one ListBuffer shared by the whole traversal, as upstream
	var refutesToKeep []int
	var seenRefutes []int
	x.collectRefutesToKeepUntilExit(cfg, cfg.Entry(), cfg.Exit().ToSeq(), &seen, &refutesToKeep, &seenRefutes, false)
	return rt.T2[[]int, []int](refutesToKeep, seenRefutes)
}

// collectRefutesToKeepUntilExit is private def collectRefutesToKeepUntilExit(cfg, current, exits, seen, refutesToKeep, seenRefutes, unreachable): Boolean:
// recursively construct a list of the IDs of all `refute false` statements that are not marked as unreachable on the
// path from the node `current` to one of the nodes in `exits` in the control-flow graph `cfg`.
//
// @param cfg           the control-flow graph
// @param current       the currently considered node in the control-flow graph
// @param exits         a list of potential exit nodes of the currently considered subgraph
// @param seen          a list of all nodes of the control-flow graph that have already been visited
// @param refutesToKeep the list of the IDs of all `refute false` statements which are not on an unreachable path
// @param seenRefutes   the list of the IDs of all `refute false` statements that were already considered
// @param unreachable   indicates whether the current node is on a path marked as unreachable
// @return `true` if some part of the path from the `current` node to one of the `exits` is unreachable, otherwise `false`
func (x *SmokeDetectionPlugin) collectRefutesToKeepUntilExit(cfg *SilverCfg, current SilverBlock, exits []SilverBlock, seen *[]SilverBlock, refutesToKeep *[]int, seenRefutes *[]int, unreachable bool) bool {
	*seen = append(*seen, current)
	elements := current.Elements()

	unreachableSuccessors := unreachable

	for _, elem := range elements {
		var leftElem Stmt
		if elem.IsLeft() {
			leftElem = elem.LeftGet()
		}
		switch v := leftElem.(type) {
		case *Unreachable:
			// Encountered `unreachable` statement -> successors of current node are unreachable
			unreachableSuccessors = true
		case *Refute:
			if _, isFalse := v.Exp().(*FalseLit); isFalse {
				// Encountered `refute false` statement -> add ID to list if it is reachable
				info := Info_GetUniqueInfo[*SmokeDetectionInfo](v.Info())
				if info.IsDefined() {
					id := info.Get().Id()
					if !unreachableSuccessors {
						*refutesToKeep = append(*refutesToKeep, id)
					}
					*seenRefutes = append(*seenRefutes, id)
				}
			}
		}
	}

	if rt.Contains(exits, current) {
		// Considered whole path
		return unreachableSuccessors
	}

	successors := rt.Filter(cfg.Successors(current), func(s SilverBlock) bool { return !rt.Contains(*seen, s) })
	joinPointMap := cfg.JoinPoints()

	if jp, ok := joinPointMap.Lookup(current); ok {
		// Current node is branch point
		joinPoint := jp
		joinPointPredecessors := cfg.Predecessors(joinPoint)
		allBranchesUnreachable := true

		for _, elem := range successors {
			unreachableBranch := x.collectRefutesToKeepUntilExit(cfg, elem, joinPointPredecessors, seen, refutesToKeep, seenRefutes, unreachableSuccessors)
			if !unreachableBranch {
				allBranchesUnreachable = false
			}
		}

		// If all paths from the branch point to the join point contain an `unreachable` statement, the code following
		// the join point (including the join point) is also unreachable.
		return x.collectRefutesToKeepUntilExit(cfg, joinPoint, exits, seen, refutesToKeep, seenRefutes, allBranchesUnreachable)
	}

	// Current node is no branch point -> collect Refute IDs for successor node
	return rt.Forall(successors, func(s SilverBlock) bool {
		return x.collectRefutesToKeepUntilExit(cfg, s, exits, seen, refutesToKeep, seenRefutes, unreachableSuccessors)
	})
}

// SmokeDetectionInfo is the case class SmokeDetectionInfo(id: Int) extends Info:
// an info used to mark AST nodes (more specifically, `refute false` statements) as used in smoke detection,
// also assigning a unique identifier to it.
//
// @param id the ID of the node
type SmokeDetectionInfo struct {
	plainInfo
	id int
}

func NewSmokeDetectionInfo(id int) *SmokeDetectionInfo { return &SmokeDetectionInfo{id: id} }
func (*SmokeDetectionInfo) Is_Info() {}
func (x *SmokeDetectionInfo) Id() int { return x.id }

// Comment is override def comment: Seq[String] = Seq(s"`refute false` #$id").
func (x *SmokeDetectionInfo) Comment() []string {
	return []string{fmt.Sprintf("`refute false` #%d", x.id)}
}

// IsCached is override def isCached: Boolean = false.
func (*SmokeDetectionInfo) IsCached() bool { return false }
func (*SmokeDetectionInfo) ProductPrefix() string { return "SmokeDetectionInfo" }
func (x *SmokeDetectionInfo) ProductElements() []any { return []any{x.id} }
