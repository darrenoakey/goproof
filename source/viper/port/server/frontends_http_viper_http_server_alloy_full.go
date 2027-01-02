//go:build !gobra_silicon_server || gobra_full_backends

// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/http/ViperHttpServer.scala

package server

import (
	"fmt"

	"gobra-direct/viper/deps/akkahttp"
	"gobra-direct/viper/deps/alloy"
	"gobra-direct/viper/rt"
)

// Keep this route in the original position after both cache-flush routes.
func (x *ViperHttpServer) optionalAlloyRoutes() []akkahttp.Route {
	generateModel := akkahttp.Path(akkahttp.PathMatcher("alloy"), func() akkahttp.Route {
		/**
		 * Send POST request to "/alloy".
		 *
		 * This will generate an instance of the given model.
		 */
		return akkahttp.Post(func() akkahttp.Route {
			// The original's local object AlloyRequest equals the request class and format declared in ViperRequests.
			return akkahttp.Entity(akkahttp.As(ViperRequests.GenerateStuff().Read), x.generateAlloyModel)
		})
	})
	return []akkahttp.Route{generateModel}
}

// generateAlloyModel is the body of the POST "/alloy" route.
func (x *ViperHttpServer) generateAlloyModel(r *AlloyGenerationRequest) akkahttp.Route {
	reject := func(reason string) akkahttp.Route {
		return completeJson(ViperIDEProtocol.AlloyGenReqReject_format(), func() *AlloyGenerationRequestReject {
			return NewAlloyGenerationRequestReject(reason)
		})
	}
	return rt.TryCatch(func() akkahttp.Route {
		reporter := alloy.NewA4Reporter()

		world := alloy.CompUtil.ParseEverything_fromString(reporter, r.Arg())

		options := alloy.NewA4Options()
		options.SetSolver(alloy.SatSolver.Parse(r.Solver()))
		options.SetSkolemDepth(1)
		options.SetNoOverflow(true)
		options.SetUnrolls(-1)

		commands := world.GetAllCommands()
		if len(commands) != 1 {
			x.GlobalLogger().Error(fmt.Sprintf("Expected only one command, but got %d", len(commands)))
			// As in the original, the route built here is discarded and execution continues.
			_ = reject(fmt.Sprintf("Expected only one command, but got %d", len(commands)))
		}
		if len(commands) == 0 {
			panic(newAlloyIndexOutOfBoundsException())
		}
		command := commands[0]
		solution := alloy.TranslateAlloyToKodkod.Execute_command(reporter, world.GetAllReachableSigs(), command, options)
		if solution.Satisfiable() {
			x.GlobalLogger().Info("Model is satisfiable")
			return completeJson(ViperIDEProtocol.AlloyGenReqComplete_format(), func() *AlloyGenerationRequestComplete {
				return NewAlloyGenerationRequestComplete(alloySolution{solution})
			})
		} else {
			x.GlobalLogger().Info("Model could not be satisfied.")
			return reject("Model could not be satisfied.")
		}
	}, func(e error) (akkahttp.Route, bool) {
		x.GlobalLogger().Error(fmt.Sprintf("An exception occurred during model-generation:\n%s", rt.Str(e)))
		return reject(fmt.Sprintf("An exception occurred during model-generation:\n%s", rt.Str(e))), true
	}, nil)
}

// alloyIndexOutOfBoundsException is thrown by commands.get(0) on an empty command list.
type alloyIndexOutOfBoundsException struct{ rt.Throwable }

func newAlloyIndexOutOfBoundsException() *alloyIndexOutOfBoundsException {
	return &alloyIndexOutOfBoundsException{rt.NewThrowable("java.lang.IndexOutOfBoundsException", "Index 0 out of bounds for length 0")}
}

// alloySolution, alloySig and alloyExprVar present the Alloy library classes at the A4Solution
// boundary declared by AlloySolutionWriter.
type alloySolution struct{ solution *alloy.A4Solution }

func (s alloySolution) GetAllReachableSigs() []AlloySig {
	return rt.Map1(s.solution.GetAllReachableSigs(), func(sig *alloy.Sig) AlloySig { return alloySig{sig} })
}
func (s alloySolution) GetAllAtoms() []AlloyExprVar {
	return rt.Map1(s.solution.GetAllAtoms(), func(atom *alloy.ExprVar) AlloyExprVar { return alloyExprVar{atom} })
}
func (s alloySolution) EvalField(field AlloyField) []A4Tuple {
	return rt.Up[A4Tuple](s.solution.EvalField(field.(*alloy.Field)))
}
func (s alloySolution) EvalSig(sig AlloySig) []A4Tuple {
	return rt.Up[A4Tuple](s.solution.EvalSig(sig.(alloySig).sig))
}

type alloySig struct{ sig *alloy.Sig }

func (s alloySig) Label() string           { return s.sig.Label() }
func (s alloySig) GetFields() []AlloyField { return rt.Up[AlloyField](s.sig.GetFields()) }

type alloyExprVar struct{ atom *alloy.ExprVar }

func (a alloyExprVar) Label() string                   { return a.atom.Label() }
func (a alloyExprVar) Type() interface{ String() string } { return a.atom.Type() }
