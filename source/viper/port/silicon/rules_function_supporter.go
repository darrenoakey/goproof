// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/FunctionSupporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
)

// FunctionSupporterT is the object functionSupporter.
type FunctionSupporterT struct{ _ byte;sourceVersions *sourceFunctionSupporterEffects }

var FunctionSupporter = &FunctionSupporterT{}

func (x *FunctionSupporterT) LimitedVersion(function *HeapDepFun) *HeapDepFun {
 x.requireOrdinaryFunctionSupporter(function)
	id := function.Id().WithSuffix2("%", "limited")
	return HeapDepFunObj.Apply2(id, function.ArgSorts(), function.ResultSort())
}

func (x *FunctionSupporterT) StatelessVersion(function *HeapDepFun, nStateArgs int) *Fun {
 x.requireOrdinaryFunctionSupporter(function)
	id := function.Id().WithSuffix2("%", "stateless")
	return FunObj.Apply2(id, rt.Drop(function.ArgSorts(), nStateArgs), Bool)
}

func (x *FunctionSupporterT) PreconditionVersion(function *HeapDepFun) *HeapDepFun {
 x.requireOrdinaryFunctionSupporter(function)
	id := function.Id().WithSuffix2("%", "precondition")
	return HeapDepFunObj.Apply2(id, function.ArgSorts(), Bool)
}

func (x *FunctionSupporterT) FrameVersion(function *HeapDepFun, nHeaps int) *Fun {
 x.requireOrdinaryFunctionSupporter(function)
	id := function.Id().WithSuffix2("%", "frame")
	return FunObj.Apply2(id, rt.Prepend[Sort](Snap, rt.Drop(function.ArgSorts(), nHeaps)), function.ResultSort())
}

func (x *FunctionSupporterT) PreconditionFrameVersion(function *HeapDepFun, nHeaps int) *Fun {
 x.requireOrdinaryFunctionSupporter(function)
	id := function.Id().WithSuffix2("%", "precondition%frame")
	return FunObj.Apply2(id, rt.Prepend[Sort](Snap, rt.Drop(function.ArgSorts(), nHeaps)), Bool)
}
