// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/transform/InternalTransform.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Provisional dependencies: none for this file beyond gobra-direct/ast/ast_internal.
package transform

import in "gobra-direct/ast/ast_internal"

// InternalTransform encodes endo-transformations of programs written in Gobra's internal language.
type InternalTransform interface {
	// Name returns the name of the transformation.
	Name() string

	// Transform is a program-to-program transformation.
	Transform(p *in.Program) *in.Program
}

// TransformMembers lifts a member-to-member transformation to a program-to-program transformation.
// Scala's trait default method `transformMembers` becomes a package function in Go.
func TransformMembers(memberTrans func(in.Member) in.Member) func(*in.Program) *in.Program {
	return func(p *in.Program) *in.Program {
		members := make([]in.Member, len(p.Members))
		for i, m := range p.Members {
			members[i] = memberTrans(m)
		}
		return in.NewProgram(p.Types, members, p.Table, p.Info)
	}
}
