// Source composition for Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedGhostOwner struct {
	memberClassification *sourcebase.ScopedCachedAttribute[ast.PMember, bool]
	separated ScopedWellDefinedness[ast.PNode]
	locations *scopedGhostLocationOwner
	isTypeGhost sourcebase.ScopedEval[ast.PType, bool]
	critical scopedCriticalSafety
	enclosingCodeRootWithResult *sourcebase.ScopedCachedAttribute[ast.PNode, ast.PCodeRootWithResult]
}

// returns and proofCall are the same owners ordinary statement typing uses.
// foreignParameter forwards with the same token to the declaring owner.
func newScopedGhostOwner(t *TypeInfoImpl, o *scopedLocalTypingOwner, returns *scopedReturnStatement,
	proofCall *sourcebase.ScopedCachedAttribute[*ast.PClosureImplProof, *ast.PInvoke],
	foreignParameter func(*sourcebase.AttributeScope, st.ExternalTypeInfo, ast.PParameter) bool,
) *scopedGhostOwner {
	if t == nil || o == nil || returns == nil || proofCall == nil || foreignParameter == nil {
		panic("scoped ghost owner requires complete owning edges")
	}
	var separated ScopedWellDefinedness[ast.PNode]
	valid := func(s *sourcebase.AttributeScope, n ast.PNode) bool {
		return separated.ValidIn(s, n)
	}
	locations := newScopedGhostLocation(o, scopedGhostLocationFrontier{
		wellSeparated: valid, parameter: foreignParameter,
	}, t.Decorators())
	isTypeGhost := newScopedGhostType(valid, o.ambiguity.ResolveIn)
	local := scopedGhostLocalRules{
		isGhostType: isTypeGhost, enclosing: o.def.EnclosingGhostIn, nonGhost: locations.noPropagation.ApplyIn,
	}
	assign := scopedGhostAssignments{
		ghost: locations, parameter: locations.ParamIn, wellSeparated: valid,
	}
	remaining := scopedGhostRemaining{
		locations: locations, local: local, assign: assign, returns: returns,
	}
	separated = newScopedGhostSeparated(t, o.children, o.EntityIn, scopedGhostSeparationLocal{
		member: local.memberIn, typ: local.typeIn, misc: local.miscIn,
		expr: func(s *sourcebase.AttributeScope, n ast.PExpression) []sourcebase.Message {
			if messages, matched := remaining.exprLocalIn(s, n); matched {
				return messages
			}
			panic("missing scoped ghost expression rule")
		},
		stmt: func(s *sourcebase.AttributeScope, n ast.PStatement) []sourcebase.Message {
			if messages, matched := remaining.stmtLocalIn(s, n); matched {
				return messages
			}
			if proof, ok := n.(*ast.PClosureImplProof); ok {
				return remaining.ghostClosureProofIn(s, proof, proofCall.ApplyIn)
			}
			panic("missing scoped ghost statement rule")
		},
	})
	return &scopedGhostOwner{
		memberClassification: newScopedMemberGhostClassification(o.def),
		separated: separated, locations: locations, isTypeGhost: isTypeGhost,
		critical: newScopedCriticalSafety(o, locations),
		enclosingCodeRootWithResult: sourcebase.ScopedDown("enclosingCodeRootWithResult", t.Decorators(), nodeReceiver[ast.PNode],
			func(*sourcebase.AttributeScope, ast.PNode) ast.PCodeRootWithResult {
				util.Violation("Statement does not root in a CodeRoot")
				return nil
			}, func(_ *sourcebase.AttributeScope, n ast.PNode) (ast.PCodeRootWithResult, bool) {
				root, ok := n.(ast.PCodeRootWithResult)
				return root, ok
			}),
	}
}

// go/Scala declaration context is supplied by the actual resolved entity.
// A foreign owner must be published already; do not fall back to the legacy
// classifier or create a nested scope while evaluating imported parameters.
type scopedParamGhostContext interface {
	ParamGhostIn(*sourcebase.AttributeScope, ast.PParameter) bool
}

var _ scopedParamGhostContext = (*TypeInfoImpl)(nil)

func scopedForeignParamGhostIn(s *sourcebase.AttributeScope, owner st.ExternalTypeInfo, n ast.PParameter) bool {
	foreign, ok := owner.(scopedParamGhostContext)
	if !ok {
		panic("declaring context does not own scoped parameter ghost classification")
	}
	return foreign.ParamGhostIn(s, n)
}

func (t *TypeInfoImpl) ParamGhostIn(s *sourcebase.AttributeScope, n ast.PParameter) bool {
	return t.requireScopedOwner().requireGhostOwner().locations.ParamIn(s,n)
}

func (o *scopedLocalTypingOwner) requireGhostOwner() *scopedGhostOwner {
	if o.ghost == nil {
		panic("scoped ghost owner queried before construction completed")
	}
	return o.ghost
}
