// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/refute/RefutePlugin.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
)

// RefutePlugin is the class RefutePlugin(reporter, logger, config, fp: FastParser) extends SilverPlugin with ParserPluginTemplate.
type RefutePlugin struct {
	SilverPluginBase
 sourceDefault *sourceDefaultPluginOwner
	ParserPluginTemplateBase
	fp *FastParser
}

func NewRefutePlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *RefutePlugin {
	x := &RefutePlugin{fp: fp}
	x.InitSelf(x)
	return x
}
func (x *RefutePlugin) Fp() *FastParser { return x.fp }

// Refute is def refute[$: P]: P[PRefute] = P((P(PRefuteKeyword) ~ exp) map (PRefute.apply _).tupled).pos: parser for refute statements.
func (x *RefutePlugin) Refute() fastparse.P[*PRefute] {
	b := x.fp.Base()
	return b.pos(fastparse.Def("refute", func() fastparse.P[PosFunc[*PRefute]] {
		return fastparse.Map(
			fastparse.Seq2(fastparse.Def("refute", func() fastparse.P[*PReserved] { return b.reservedKw(PRefuteKeyword) }), b.Exp()),
			func(t rt.Tuple2[*PReserved, PExp]) PosFunc[*PRefute] {
				return func(pos Pos) *PRefute { return NewPRefute(t.F1, t.F2, pos) }
			})
	}))
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String: add refute to the parser.
func (x *RefutePlugin) BeforeParse(input string, isImported bool) string {
	// Add new keyword
	x.fp.ParserExtension().AddNewKeywords(rt.SetOf[PKeyword](PRefuteKeyword))
	// Add new parser to the precondition
	x.fp.ParserExtension().AddNewStmtAtEnd(fastparse.Map(x.Refute(), func(s *PRefute) PStmt { return s }))
	return input
}

// BeforeVerify is override def beforeVerify(input: Program): Program: remove refute statements from the AST and add them as non-det asserts.
func (x *RefutePlugin) BeforeVerify(input *Program) *Program {
 if x.sourceDefault!=nil{
  result,known:=sourceRefuteBeforeVerify(x,input)
  if !known{panic("source Refute beforeVerify unavailable")}
  return result
 }
	transformedMethods := rt.Map1(input.Methods(), func(method *Method) *Method {
		refutesInMethod := 0
		strategy := ViperStrategyObj.Slim(func(n Node) (Node, bool) {
			if r, ok := n.(*Refute); ok {
				refutesInMethod++
				nonDetLocalVarDecl := NewLocalVarDecl(fmt.Sprintf("__plugin_refute_nondet%d", refutesInMethod), Bool, r.Pos(), NoInfo, NoTrafos)
				return NewSeqn([]Stmt{
					NewIf(nonDetLocalVarDecl.LocalVar(),
						NewSeqn([]Stmt{
							NewAssert(r.Exp(), r.Pos(), NewRefuteInfo(r), NoTrafos),
							NewInhale(BoolLitObj.Apply(false, r.Pos(), NoInfo, NoTrafos), r.Pos(), Synthesized, NoTrafos),
						}, nil, r.Pos(), NoInfo, NoTrafos),
						NewSeqn(nil, nil, r.Pos(), NoInfo, NoTrafos), r.Pos(), NoInfo, NoTrafos),
				}, []Declaration{nonDetLocalVarDecl}, r.Pos(), NoInfo, NoTrafos), true
			}
			return n, false
		}, Traverse.TopDown())
		return strategy.RecurseFunc(func(n Node) ([]any, bool) {
			if m, ok := n.(*Method); ok {
				return []any{m.Body()}, true
			}
			return nil, false
		}).Execute(method).(*Method)
	})
	return NewProgram(input.Domains(), input.Fields(), input.Functions(), input.Predicates(), transformedMethods, input.Extensions(), input.Pos(), input.Info(), input.ErrT())
}

// MapEntityVerificationResult is override def mapEntityVerificationResult(entity: Entity, input: VerificationResult): VerificationResult.
// Remove refutation related errors for the current entity and add refuteAsserts in this entity that didn't report an error.
func (x *RefutePlugin) MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult {
 if x.sourceDefault!=nil{
   n,k:=entity.(Node);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Refute entity node"})}
   v,k:=sourceRefuteMapVerificationResult(x,n,input,sourcePrettyRenderRefutationNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Refute entity result"})};return v
 }
	return x.mapVerificationResultsForNode(entity.(Node), input)
}

// MapVerificationResult is override def mapVerificationResult(program: Program, input: VerificationResult): VerificationResult.
// Remove refutation related errors (for all entities) and add refuteAsserts (for all entities) that didn't report an error.
func (x *RefutePlugin) MapVerificationResult(program *Program, input VerificationResult) VerificationResult {
 if x.sourceDefault!=nil{v,k:=sourceRefuteMapVerificationResult(x,program,input,sourcePrettyRenderRefutationNode);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Refute Program result"})};return v}
	return x.mapVerificationResultsForNode(program, input)
}

// mapVerificationResultsForNode is private def mapVerificationResultsForNode(n: Node, input: VerificationResult): VerificationResult.
func (x *RefutePlugin) mapVerificationResultsForNode(n Node, input VerificationResult) VerificationResult {
	var refutesForWhichErrorOccurred []rt.Tuple2[*Refute, Position]
	var otherErrors []AbstractError
	if failure, ok := input.(*Failure); ok {
		for _, err := range failure.Errors() {
			if af, ok := err.(*AssertFailed); ok {
				if info := NodeWithRefuteInfo.Unapply(af.OffendingNode()); info.IsDefined() {
					r := info.Get().Refute()
					refutesForWhichErrorOccurred = append(refutesForWhichErrorOccurred, rt.T2[*Refute, Position](r, r.Pos()))
					continue
				}
			}
			otherErrors = append(otherErrors, err)
		}
	}
	refutesContainedInNode := Node_DeepCollect(n, func(node Node) (rt.Tuple2[*Refute, Position], bool) {
		if info := NodeWithRefuteInfo.Unapply(node); info.IsDefined() {
			r := info.Get().Refute()
			return rt.T2[*Refute, Position](r, r.Pos()), true
		}
		return rt.Tuple2[*Refute, Position]{}, false
	})
	// note that we include positional information in `refutesForWhichErrorOccurred` and `refutesContainedInNode` such
	// that we do not miss errors just because the same refute statement occurs multiple times
	var missingErrorsInNode []AbstractError
	for _, rc := range refutesContainedInNode {
		found := false
		for _, re := range refutesForWhichErrorOccurred {
			if rt.Equal(rc, re) {
				found = true
				break
			}
		}
		if !found {
			missingErrorsInNode = append(missingErrorsInNode, NewRefuteFailed(rc.F1, NewRefutationTrue(rc.F1.Exp()), false))
		}
	}
	errors := rt.Concat(otherErrors, missingErrorsInNode)
	if len(errors) == 0 {
		return Success
	}
	return NewFailure(errors)
}

// NodeWithRefuteInfoT is the object NodeWithRefuteInfo.
type NodeWithRefuteInfoT struct{ _ byte }

// NodeWithRefuteInfo is the singleton object NodeWithRefuteInfo.
var NodeWithRefuteInfo = &NodeWithRefuteInfoT{}

// Unapply is def unapply(node: Node): Option[RefuteInfo].
func (*NodeWithRefuteInfoT) Unapply(node Node) rt.Option[*RefuteInfo] {
	if i, ok := node.(Infoed); ok {
		return Info_GetUniqueInfo[*RefuteInfo](i.Info())
	}
	return rt.None[*RefuteInfo]()
}
