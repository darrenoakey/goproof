// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Permissions.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// PermissionsT holds utility methods for permissions.
type PermissionsT struct{ _ byte }

// Permissions is the object Permissions.
var Permissions = &PermissionsT{}

func (*PermissionsT) PositivityConstraints(exp Exp) []Exp {
	rt.Assert(exp.Typ() == Perm, func() string {
		return fmt.Sprintf("Expected expression of type Perm, but found %s (%s)", rt.Str(exp.Typ()), rt.JavaClassName("viper.silver.ast", exp.Typ()))
	})

	var constraints []Exp
	if Permissions.IsConditional(exp) {
		constraints = nil
	} else {
		constraints = []Exp{exp}
	}

	rt.Assert(rt.Forall(constraints, func(c Exp) bool { return c.Typ() == Perm }), func() string {
		return fmt.Sprintf("Expected all expressions to be of type Perm (in %s)", rt.Str(constraints))
	})

	return constraints
}

func (*PermissionsT) IsConditional(exp Exp) bool {
	return Node_ExistsDefined[struct{}](exp, func(n Node) (struct{}, bool) {
		_, ok := n.(*CondExp)
		return struct{}{}, ok
	})
}

func (*PermissionsT) MultiplyExpByPerm(e Exp, permFactor Exp) Exp {
	rt.Assert(permFactor.Typ() == Perm, func() string {
		return "Internal error: attempted to permission-scale expression " + rt.Str(e) +
			" by non-permission-typed expression " + rt.Str(permFactor)
	})

	multiplyPermOpt := func(op rt.Option[Exp]) rt.Option[Exp] {
		if op.IsDefined() {
			p := op.Get()
			return rt.Some[Exp](NewPermMul(p, permFactor, p.Pos(), p.Info(), NoTrafos))
		}
		return rt.Some(permFactor)
	}

	if _, ok := permFactor.(*FullPerm); ok {
		return e
	}
	return rt.As[Exp](e.Transform(func(n Node) (Node, bool) {
		switch x := n.(type) {
		case *FieldAccessPredicate:
			return NewFieldAccessPredicate(rt.As[*FieldAccess](x.Loc()), multiplyPermOpt(x.PermExp()), x.Pos(), x.Info(), NoTrafos), true
		case *PredicateAccessPredicate:
			return NewPredicateAccessPredicate(rt.As[*PredicateAccess](x.Loc()), multiplyPermOpt(x.PermExp()), x.Pos(), x.Info(), NoTrafos), true
		case *MagicWand:
			panic(rt.NewRuntimeException("Cannot yet permission-scale magic wands"))
		}
		return nil, false
	}, Traverse.Innermost()))
}
