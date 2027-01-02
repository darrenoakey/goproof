// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostTyping.scala:21-26,244-245,265-274. The scoped owner is dormant.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/viper/rt"
)

// Unlike ghost expression inference, the original member classification is
// an ordinary attribute, not guarded by wellGhostSeparated.
func newScopedMemberGhostClassification(def *scopedDefEntity) *sourcebase.ScopedCachedAttribute[ast.PMember, bool] {
	return &sourcebase.ScopedCachedAttribute[ast.PMember, bool]{
		Name: "ghostMemberClassification",
		Node: nodeReceiver[ast.PMember],
		Compute: func(s *sourcebase.AttributeScope, n ast.PMember) bool {
			if _, ghost := n.(ast.PGhostMember); ghost {
				return true
			}
			return def.EnclosingGhostIn(s, n)
		},
	}
}

// MemberGhostIn queries the single member classification attribute allocated
// with this ghost owner, retaining the caller's scope throughout.
func (g *scopedGhostOwner) MemberGhostIn(s *sourcebase.AttributeScope, n ast.PMember) bool {
	return g.memberClassification.ApplyIn(s, n)
}

// StructClauseGhostIn and InterfaceClauseGhostIn are pure pattern matches in
// the original GhostClassifier implementation. They do not create or inspect
// a scope, nor evaluate any type or ghost-inference attribute.
func (g *scopedGhostOwner) StructClauseGhostIn(_ *sourcebase.AttributeScope, clause ast.PStructClause) bool {
	switch clause.(type) {
	case ast.PActualStructClause:
		return false
	case *ast.PExplicitGhostStructClause:
		return true
	}
	panic(rt.NewMatchError(clause))
}

func (g *scopedGhostOwner) InterfaceClauseGhostIn(_ *sourcebase.AttributeScope, clause ast.PInterfaceClause) bool {
	switch m := clause.(type) {
	case *ast.PInterfaceName:
		return false
	case *ast.PMethodSig:
		return m.IsGhost
	case *ast.PMPredicateSig:
		return true
	}
	panic(rt.NewMatchError(clause))
}
