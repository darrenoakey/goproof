// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: MemberResolution.scala:33-43, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant explicit-request projections of the four member factory methods.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)

// Each factory is an original defEntity attribute lookup followed by the
// original concrete asInstanceOf. The retained attribute constructs the
// member once from the actual declaration and owning context. Do not allocate
// a replacement, start another scope, or re-run a constructor's ghost query.
func (q scopedTypeQueryView) CreateMethodImpl(n *ast.PMethodDecl) *st.MethodImpl {
    return rt.As[*st.MethodImpl](q.owner.DefEntityIn(q.scope,n.Id))
}

func (t *TypeInfoImpl) CreateMethodImplIn(s *sourcebase.AttributeScope,n *ast.PMethodDecl) *st.MethodImpl {
    return t.scopedTypeQueriesIn(s).CreateMethodImpl(n)
}

func (q scopedTypeQueryView) CreateMethodSpec(n *ast.PMethodSig) *st.MethodSpec {
    return rt.As[*st.MethodSpec](q.owner.DefEntityIn(q.scope,n.Id))
}

func (t *TypeInfoImpl) CreateMethodSpecIn(s *sourcebase.AttributeScope,n *ast.PMethodSig) *st.MethodSpec {
    return t.scopedTypeQueriesIn(s).CreateMethodSpec(n)
}

func (q scopedTypeQueryView) CreateMPredImpl(n *ast.PMPredicateDecl) *st.MPredicateImpl {
    return rt.As[*st.MPredicateImpl](q.owner.DefEntityIn(q.scope,n.Id))
}

func (t *TypeInfoImpl) CreateMPredImplIn(s *sourcebase.AttributeScope,n *ast.PMPredicateDecl) *st.MPredicateImpl {
    return t.scopedTypeQueriesIn(s).CreateMPredImpl(n)
}

func (q scopedTypeQueryView) CreateMPredSpec(n *ast.PMPredicateSig) *st.MPredicateSpec {
    return rt.As[*st.MPredicateSpec](q.owner.DefEntityIn(q.scope,n.Id))
}

func (t *TypeInfoImpl) CreateMPredSpecIn(s *sourcebase.AttributeScope,n *ast.PMPredicateSig) *st.MPredicateSpec {
    return t.scopedTypeQueriesIn(s).CreateMPredSpec(n)
}
