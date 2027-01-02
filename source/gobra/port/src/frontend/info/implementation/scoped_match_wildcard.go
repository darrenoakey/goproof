// Source: typing/ghost/GhostMiscTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06 (MPL-2.0; Copyright (c) 2011-2020 ETH Zurich).
package implementation

import (

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedMatchWildcard struct {
	parent scopedNodeRelation
	symb sourcebase.ScopedEval[ast.PType,st.Type]
	expr sourcebase.ScopedEval[ast.PExpression,st.Type]
	underlying sourcebase.ScopedEval[st.Type,st.Type]
}

func (m *scopedMatchWildcard) TypeIn(s *sourcebase.AttributeScope, w *ast.PMatchWildcard) st.Type {
	parent := m.parent.Apply(w)
	if len(parent) == 0 {
		util.Violation("Did not find root for wildcard in wildcardMatchType")
	}
	switch p := parent[0].(type) {
	case *ast.PMatchAdt:
		index := -1
		for i, field := range p.Fields.Values() {
			if field == w { index = i; break }
		}
		clause := m.underlying(s, m.symb(s,p.Clause)).(*st.AdtClauseT)
		if index < len(clause.Fields()) { return clause.TypeAt(index) }
		return st.UnknownType
	case *ast.PMatchExpCase:
		if parents := m.parent.Apply(p); len(parents) != 0 {
			if root, ok := parents[0].(*ast.PMatchExp); ok { return m.expr(s,root.Exp) }
		}
	case *ast.PMatchStmtCase:
		if parents := m.parent.Apply(p); len(parents) != 0 {
			if root, ok := parents[0].(*ast.PMatchStatement); ok { return m.expr(s,root.Exp) }
		}
	}
	util.Violation("Found wildcard with unexpected root in wildcardMatchType")
	return nil
}
