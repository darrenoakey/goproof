// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/smoke/UnreachableASTExtension.scala

package silver

import "gobra-direct/viper/rt"

type Unreachable struct {
	StmtBase
	prettyPrint rt.Lazy[Cont]
}

func NewUnreachable(pos Position, info Info, errT ErrorTrafo) *Unreachable {
	x := &Unreachable{StmtBase: StmtBase{pos: pos, info: info, errT: errT}}
	x.InitSelf(x)
	return x
}

func (*Unreachable) Is_ExtensionStmt() {}
func (x *Unreachable) PrettyPrint() Cont {
	return x.prettyPrint.Get(func() Cont { return FastPrettyPrinter.Text("unreachable") })
}

func (*Unreachable) ExtensionSubnodes() []Node { return nil }
func (*Unreachable) DeclarationsInParentScope() []Declaration { return nil }

func (*Unreachable) ProductPrefix() string { return "Unreachable" }
func (*Unreachable) ProductElements() []any { return nil }
func (*Unreachable) ConstructFrom(args []any) any {
	return NewUnreachable(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}
