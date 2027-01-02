// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/predicateinstance/PredicateInstancePlugin.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
)

// PredicateInstancePlugin is the class PredicateInstancePlugin(reporter, logger, config, fp: FastParser) extends SilverPlugin with ParserPluginTemplate.
type PredicateInstancePlugin struct {
	SilverPluginBase
 sourceDefault *sourceDefaultPluginOwner
	ParserPluginTemplateBase
	fp *FastParser
	errT ErrorTrafo
}

func NewPredicateInstancePlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *PredicateInstancePlugin {
	x := &PredicateInstancePlugin{fp: fp}
	x.InitSelf(x)
	x.errT = NewErrTrafo(func(e AbstractVerificationError) (AbstractVerificationError, bool) {
		if pia, ok := e.(*PreconditionInAppFalse); ok {
			return NewPredicateInstanceNoAccess(pia.OffendingNode(), pia.Reason(), pia.Cached()), true
		}
		return nil, false
	})
	return x
}

// PredicateInstance is def predicateInstance[$: P]: P[PPredicateInstance] = P((P(PMarkerSymbol) ~ predAcc).map { case (m, p) => PPredicateInstance(m, p.idnref.retype(), p.callArgs)(_) }).pos: parser for declaring predicate instances.
func (x *PredicateInstancePlugin) PredicateInstance() fastparse.P[*PPredicateInstance] {
	b := x.fp.Base()
	return b.posRule("predicateInstance", func() fastparse.P[PosFunc[*PPredicateInstance]] {
		return fastparse.Map(
			fastparse.Seq2(fastparse.Def("predicateInstance", func() fastparse.P[*PReserved] { return b.reservedSym(PMarkerSymbol) }), b.PredAcc()),
			func(t rt.Tuple2[*PReserved, *PCall]) PosFunc[*PPredicateInstance] {
				return func(pos Pos) *PPredicateInstance {
					return NewPPredicateInstance(t.F1, PIdnRef_Retype[*PPredicate](t.F2.CallableIdnref()), t.F2.CallArgs(), pos)
				}
			})
	})
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String.
func (x *PredicateInstancePlugin) BeforeParse(input string, isImported bool) string {
	// Add new keyword
	x.fp.ParserExtension().AddNewExpAtStart(fastparse.Map(x.PredicateInstance(), func(e *PPredicateInstance) PExp { return e }))
	return input
}

// BeforeVerify is override def beforeVerify(input: Program): Program: generate for predicates the predicate instance function; transform predicate instances AST nodes into function calls (to the respective predicate instance functions).
func (x *PredicateInstancePlugin) BeforeVerify(input *Program) *Program {
 if x.sourceDefault!=nil{
   result,k:=sourcePIBeforeVerify(x,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateInstance BottomUp beforeVerify"})};return result
 }
	predicateInstanceDomain := input.FindDomainOptionally("PredicateInstance")

	// list of all created predicate instance functions
	createdPIFunctions := rt.NewMutMap[string, *Function]()

	getPIFunction := func(predicateInstance *PredicateInstance, program *Program) *FuncApp {
		if piFunction, ok := createdPIFunctions.Lookup(predicateInstance.P()); ok {
			return FuncAppObj.Apply(piFunction, predicateInstance.Args(), predicateInstance.Pos(), predicateInstance.Info(), x.errT)
		}
		piFunctionName := fmt.Sprintf("PI_%s", predicateInstance.P())
		pred := program.FindPredicate(predicateInstance.P())
		formalArgs := rt.CastSeq[*LocalVarDecl](pred.FormalArgs())
		predicateAccess := NewPredicateAccess(rt.Map1(formalArgs, func(a *LocalVarDecl) Exp { return a.LocalVar() }), pred.Name(), predicateInstance.Pos(), predicateInstance.Info(), predicateInstance.ErrT())
		predicateAccessPredicate := NewPredicateAccessPredicate(predicateAccess, rt.Some[Exp](NewWildcardPerm(NoPosition, NoInfo, NoTrafos)), predicateInstance.Pos(), predicateInstance.Info(), predicateInstance.ErrT())
		domain := predicateInstanceDomain.Get()
		newPIFunction := NewFunction(piFunctionName,
			formalArgs,
			DomainTypeObj.Apply(domain, rt.EmptyMap[*TypeVar, Type]()),
			[]Exp{predicateAccessPredicate},
			nil,
			rt.None[Exp](), domain.Pos(), domain.Info(), NoTrafos)
		createdPIFunctions.Put(predicateInstance.P(), newPIFunction)
		return FuncAppObj.Apply(newPIFunction, predicateInstance.Args(), predicateInstance.Pos(), predicateInstance.Info(), x.errT)
	}

	newProgram := ViperStrategyObj.Slim(func(n Node) (Node, bool) {
		switch v := n.(type) {
		case *PredicateInstance:
			if predicateInstanceDomain.IsEmpty() {
				x.reportPredicateInstanceNotDefined(v.Pos())
				return v, true
			}
			return getPIFunction(v, input), true
		case *Program:
			return NewProgram(v.Domains(), v.Fields(), rt.Concat(v.Functions(), createdPIFunctions.Values()), v.Predicates(), v.Methods(), v.Extensions(), v.Pos(), v.Info(), v.ErrT()), true
		}
		return nil, false
	}, Traverse.BottomUp()).Execute(input).(*Program)
	return newProgram
}

// MapEntityVerificationResult is override def mapEntityVerificationResult(entity: Entity, input: VerificationResult): VerificationResult.
func (x *PredicateInstancePlugin) MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult {
	return x.translateVerificationResult(input)
}

// MapVerificationResult is override def mapVerificationResult(program: Program, input: VerificationResult): VerificationResult: initiate the error transformer for possibly predicate instances related errors.
func (x *PredicateInstancePlugin) MapVerificationResult(program *Program, input VerificationResult) VerificationResult {
	return x.translateVerificationResult(input)
}

// translateVerificationResult is private def translateVerificationResult(input: VerificationResult): VerificationResult.
func (x *PredicateInstancePlugin) translateVerificationResult(input VerificationResult) VerificationResult {
 if x.sourceDefault!=nil{v,k:=sourcePIMapVerificationResult(x,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PI result"})};return v}
	switch v := input.(type) {
	case *SuccessT:
		return input
	case *Failure:
		return NewFailure(rt.Map1(v.Errors(), func(e AbstractError) AbstractError {
			if pia, ok := e.(*PreconditionInAppFalse); ok {
				return pia.TransformedError()
			}
			return e
		}))
	}
	panic(rt.NewMatchError(input))
}

// reportPredicateInstanceNotDefined is private def reportPredicateInstanceNotDefined(pos: Position): Unit.
func (x *PredicateInstancePlugin) reportPredicateInstanceNotDefined(pos Position) {
	x.ReportError(NewConsistencyError("PredicateInstance domain is needed but not declared.", pos))
}
