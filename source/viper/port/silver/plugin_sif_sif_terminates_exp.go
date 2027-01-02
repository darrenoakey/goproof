// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source fragment: Silver src/main/scala/viper/silver/plugin/sif/SIFAstExtensions.scala

package silver

import "gobra-direct/viper/rt"

type SIFTerminatesExp struct {
	expBase
	cond Exp
}

func NewSIFTerminatesExp(cond Exp, pos Position, info Info, errT ErrorTrafo) *SIFTerminatesExp {
	x := &SIFTerminatesExp{cond: cond}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (*SIFTerminatesExp) Is_ExtensionExp() {}
func (x *SIFTerminatesExp) Cond() Exp { return x.cond }
func (x *SIFTerminatesExp) ExtensionSubnodes() []Node { return []Node{x.cond} }
func (*SIFTerminatesExp) Typ() Type { return Bool }
func (x *SIFTerminatesExp) VerifyExtExp() VerificationResult {
	const message = "SIFTerminatesExp: verifyExtExp has not been implemented."
	rt.Assert(false, func() string { return message })
	return NewFailure([]AbstractError{NewConsistencyError(message, x.Pos())})
}
func (x *SIFTerminatesExp) PrettyPrint() Cont {
	return NewContOps(FastPrettyPrinter.Text("terminates under condition")).LtPlusGt(FastPrettyPrinter.Show(x.cond))
}
func (x *SIFTerminatesExp) ExtensionIsPure() bool { return x.cond.IsPure() }
func (*SIFTerminatesExp) ExtensionIsValidTrigger() bool { return false }
func (*SIFTerminatesExp) ExtensionIsForbiddenInTrigger() bool { return true }
func (*SIFTerminatesExp) ProductPrefix() string { return "SIFTerminatesExp" }
func (x *SIFTerminatesExp) ProductElements() []any { return []any{x.cond} }
func (*SIFTerminatesExp) ConstructFrom(args []any) any {
	return NewSIFTerminatesExp(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}
