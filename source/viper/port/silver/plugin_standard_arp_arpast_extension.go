// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/arp/ARPASTExtension.scala

package silver

import "gobra-direct/viper/rt"

// RdPerm is an abstract read permission rd, encoded away by ARPPlugin before verification.
type RdPerm struct {
	expBase
}

func NewRdPerm(pos Position, info Info, errT ErrorTrafo) *RdPerm {
	x := &RdPerm{}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}

func (*RdPerm) Is_ExtensionExp() {}
func (*RdPerm) ExtensionIsPure() bool { return true }
func (*RdPerm) ExtensionSubnodes() []Node { return nil }
func (*RdPerm) Typ() Type { return Perm }
func (*RdPerm) VerifyExtExp() VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*RdPerm) PrettyPrint() Cont { return FastPrettyPrinter.Text("rd") }

func (*RdPerm) ExtensionIsValidTrigger() bool { return false }
func (*RdPerm) ExtensionIsForbiddenInTrigger() bool { return true }

func (*RdPerm) ProductPrefix() string { return "RdPerm" }
func (*RdPerm) ProductElements() []any { return nil }
func (*RdPerm) ConstructFrom(args []any) any {
	return NewRdPerm(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}
