// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// TypeInfoImpl.scala regular/isPureExpression; AmbiguityResolution.scala
// isDef/exprOrType/resolve; Addressability.scala addressability/addressableVar.
// Extend the existing synchronous request view only. No published façade,
// retained scope, new attribute, legacy fallback or new operation.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/theory"
    "gobra-direct/util"
)

// regular: exactly one entity query followed by the original Regular
// match and violation. Return the existing entity, not a new wrapper.
func (q scopedTypeQueryView) Regular(n ast.PIdnNode) st.Regular {
    if r,ok:=q.owner.EntityIn(q.scope,n).(st.Regular); ok {
        return r
    }
    util.Violation("found non-regular entity")
    return nil
}

// isDef delegates the original sequentialDefenv.in(n), serialize(n)
// predicate to the retained scoped implementation.
func (q scopedTypeQueryView) IsDef(n *ast.PIdnUnk) bool {
    return q.owner.IsDefIn(q.scope,n)
}

// Preserve the original Either carrier (one defined arm) and Option
// carrier. Resolving a node is distinct from merely classifying it.
func (q scopedTypeQueryView) ExprOrType(n ast.PExpressionOrType) (ast.PExpression,ast.PType) {
    return q.owner.ambiguity.ExprOrTypeIn(q.scope,n)
}

func (q scopedTypeQueryView) Resolve(n ast.PExpressionOrType) (ap.Pattern,bool) {
    return q.owner.ambiguity.ResolveIn(q.scope,n)
}

// The original trait uses its respective cached attribute directly.
func (q scopedTypeQueryView) Addressability(n ast.PExpression) theory.Addressability {
    return q.owner.addressability.ModifierIn(q.scope,n)
}

func (q scopedTypeQueryView) AddressableVar(n ast.PIdnNode) theory.Addressability {
    return q.owner.addressability.VariableIn(q.scope,n)
}

// The public source Boolean is strong-purity message emptiness, not
// weak purity, well-definedness or a cached semantic default.
func (q scopedTypeQueryView) IsPureExpression(n ast.PExpression) bool {
    return len(q.owner.IsPureExprIn(q.scope,n))==0
}
