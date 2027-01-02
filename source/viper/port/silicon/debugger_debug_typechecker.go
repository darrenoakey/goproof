// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/debugger/DebugTypechecker.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// DebugResolver is class DebugResolver(override val p: PProgram, names: NameAnalyser) extends Resolver(p).
type DebugResolver struct {
	silver.Resolver
	typechecker *DebugTypeChecker
}

// NewDebugResolver constructs a DebugResolver. As upstream, the parameter names only reaches the type checker:
// Resolver(p) creates its own name analyser.
func NewDebugResolver(p *silver.PProgram, names *silver.NameAnalyser) *DebugResolver {
	x := &DebugResolver{typechecker: NewDebugTypeChecker(names)}
	x.InitResolver(p, &x.typechecker.TypeChecker)
	return x
}

func (*DebugResolver) ProductPrefix() string { return "Resolver" }

// Typechecker is override val typechecker: DebugTypeChecker.
func (x *DebugResolver) Typechecker() *DebugTypeChecker { return x.typechecker }

// DebugTypeChecker is class DebugTypeChecker(override val names: NameAnalyser) extends TypeChecker(names).
type DebugTypeChecker struct {
	silver.TypeChecker
	debugVariableTypes rt.Map[string, silver.PType]
}

// NewDebugTypeChecker constructs a DebugTypeChecker.
func NewDebugTypeChecker(names *silver.NameAnalyser) *DebugTypeChecker {
	x := &DebugTypeChecker{}
	x.InitTypeChecker(x, names)
	return x
}

func (x *DebugTypeChecker) DebugVariableTypes() rt.Map[string, silver.PType] {
	return x.debugVariableTypes
}
func (x *DebugTypeChecker) SetDebugVariableTypes(v rt.Map[string, silver.PType]) {
	x.debugVariableTypes = v
}

// CheckInternal is the override of checkInternal in DebugTypeChecker.
func (x *DebugTypeChecker) CheckInternal(exp silver.PExp) {
	if pviu, ok := exp.(*silver.PVersionedIdnUseExp); ok {
		x.AcceptAndCheckTypedEntityWithVersion([]*silver.PVersionedIdnUseExp{pviu},
			func() string { return "Could not resolve the type of " + pviu.VersionedName() })
	} else {
		x.TypeChecker.CheckInternal(exp)
	}
}

// AcceptAndCheckTypedEntityWithVersion is DebugTypeChecker.acceptAndCheckTypedEntityWithVersion.
func (x *DebugTypeChecker) AcceptAndCheckTypedEntityWithVersion(idnUses []*silver.PVersionedIdnUseExp, errorMessage func() string) {
	for _, use := range idnUses {
		decl1 := x.debugVariableTypes.Get(use.VersionedName())
		if value, ok := decl1.Unpack(); ok {
			use.SetTyp(value)
		} else {
			x.SetMessages(rt.Append(x.Messages(), silver.FastMessaging.Message(use, errorMessage(), true, true)...))
		}
	}
}
