// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostStmtTyping.scala closureImplProofCallAttr; NameResolution.scala tryLookupAt.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/rt"
)

// newScopedClosureProofCall is the single optional owner binding of the
// pinned proof call attribute; initialization performs no recursive lookups.
func newScopedClosureProofCall(o *scopedLocalTypingOwner) *sourcebase.ScopedCachedAttribute[*ast.PClosureImplProof, *ast.PInvoke] {
	return &sourcebase.ScopedCachedAttribute[*ast.PClosureImplProof, *ast.PInvoke]{
		Name: "closureImplProofCallAttr",
		Node: nodeReceiver[*ast.PClosureImplProof],
		Compute: func(s *sourcebase.AttributeScope, proof *ast.PClosureImplProof) *ast.PInvoke {
			call, ok := o.scopedFindClosureProofCallIn(s, proof)
			if !ok {
				panic(rt.NewNoSuchElementException("None.get"))
			}
			return call
		},
	}
}

func (o *scopedLocalTypingOwner) scopedFindClosureProofCallIn(s *sourcebase.AttributeScope, n ast.PNode) (*ast.PInvoke, bool) {
	if call, ok := n.(*ast.PInvoke); ok {
		resolved, _ := o.ambiguity.ResolveIn(s, call)
		switch resolved.(type) {
		case *ap.FunctionCall, *ap.ClosureCall:
			return call, true
		default:
			// Never descend into an invocation, even one which resolves to
			// a different kind. The caller continues at the next sibling.
			return nil, false
		}
	}
	for _, child := range o.children.child.Apply(n) {
		if call, ok := o.scopedFindClosureProofCallIn(s, child); ok {
			return call, true
		}
	}
	return nil, false
}

// scopedProofLookupAtIn is the incoming lexical sequence only, not EntityIn.
// In particular, it must not fall back to package, import, or late resolution.
func (o *scopedLocalTypingOwner) scopedProofLookupAtIn(s *sourcebase.AttributeScope, id ast.PIdnNode, at ast.PNode) (st.Entity, bool) {
	return scopedLookupEnv(o.sequential.In(s, at), serialize(id))
}

// scopedFirstClosureProofDiagnostics takes six already-evaluated rule results;
// Go evaluates their call arguments in source order, matching Scala's eager Seq.
func scopedFirstClosureProofDiagnostics(names, shadowing, pureBody, pureShape, bodyShape, termination []sourcebase.Message) []sourcebase.Message {
	for _, out := range [][]sourcebase.Message{names, shadowing, pureBody, pureShape, bodyShape, termination} {
		if len(out) != 0 {
			return out
		}
	}
	return sourcebase.NoMessages()
}
