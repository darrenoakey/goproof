// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/transformation/Trafo.scala

package silver

import "gobra-direct/viper/rt"

// Trafo combines ProgramManager (which manages name conflicts), FunctionCheck
// (which generates termination checks for functions), and MethodCheck (which
// generates termination checks for methods and whiles).
type Trafo struct {
 sourceTrafo *sourceTerminationTrafoOwner
	ProgramManagerBase
	DecreasesCheckBase
	NestedPredicatesBase
	ExpTransformerBase
	FunctionCheckBase
	MethodCheckBase
	program *Program
	reportError func(AbstractError)
	respectFuncPermAmounts bool
	transformedProgram_ rt.Option[*Program]
}

// NewTrafo is the constructor of Trafo.
//
// @param program     The program to be extended with termination checks.
// @param reportError Interface to report errors occurring during transformation.
func NewTrafo(program *Program, reportError func(AbstractError), respectFuncPermAmounts bool) *Trafo {
 if ScopedSourceProgramMarked(program){panic(SourceAnnotationInfoUnavailable{Stage:"source Termination Trafo native constructor held"})}
	x := &Trafo{program: program, reportError: reportError, respectFuncPermAmounts: respectFuncPermAmounts}
	x.InitProgramManager(x)
	x.InitDecreasesCheck(x)
	x.InitNestedPredicates(x)
	x.InitExpTransformer(x)
	x.InitFunctionCheck(x)
	x.InitMethodCheck(x)
	return x
}

func (x *Trafo) Program() *Program { return x.program }
func (x *Trafo) ReportError() func(AbstractError) { return x.reportError }
func (x *Trafo) RespectFuncPermAmounts() bool { return x.respectFuncPermAmounts }
// TransformExp picks the FunctionCheck override of ExpTransformer.transformExp, as the Scala linearization does.
func (x *Trafo) TransformExp(e Exp, c ExpressionContext, inhaleExp bool) Stmt {
	return x.FunctionCheckBase.TransformExp(e, c, inhaleExp)
}

func (x *Trafo) transformedProgram() rt.Option[*Program] { return x.transformedProgram_ }

// GetTransformedProgram returns the program including the termination checks.
func (x *Trafo) GetTransformedProgram() *Program {
 if x.sourceTrafo!=nil{p,k:=sourceTrafoGetTransformedProgram(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source Termination Trafo positive transform held"})};return p}
	if transformed, ok := x.transformedProgram().Unpack(); ok {
		return transformed
	}
	program := x.Program()
	proofMethods := rt.FlatMap(program.Functions(), func(f *Function) []*Method {
		return x.GenerateProofMethods(f, x.RespectFuncPermAmounts())
	})
	newMethods := rt.Map1(program.Methods(), x.TransformMethod)
	newProgram := NewProgram(program.Domains(), program.Fields(), program.Functions(), program.Predicates(), rt.Concat(newMethods, proofMethods), program.Extensions(), program.Pos(), program.Info(), program.ErrT())
	x.transformedProgram_ = rt.Some(newProgram)
	return newProgram
}
