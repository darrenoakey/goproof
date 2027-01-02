// Private donor: compose exact already-staged Gobra local producers;
// no TypeInfoImpl activation, no fallback to unscoped paths.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

func (o *scopedLocalTypingOwner) IsStmtWellDefinedIn(s *sourcebase.AttributeScope,n ast.PStatement) bool {
    return o.stmtWellDef.ValidIn(s,n)
}
func (o *scopedLocalTypingOwner) IsSpecWellDefinedIn(s *sourcebase.AttributeScope,n ast.PSpecification) bool {
    return o.specWellDef.ValidIn(s,n)
}

func newScopedCompleteSpecSafety(o *scopedLocalTypingOwner,parent scopedNodeRelation,rawEq scopedBinaryTypes) ScopedWellDefinedness[ast.PSpecification] {
    return ScopedWellDef("wellDefSpec",
        func(s *sourcebase.AttributeScope,n ast.PSpecification) bool { return o.children.visitChildren(s,n) },
        func(s *sourcebase.AttributeScope,n ast.PSpecification) []sourcebase.Message {
            if out,ok:=o.scopedFunctionSpecLocalIn(s,n,parent,rawEq); ok { return out }
            if out,ok:=o.scopedLoopSpecLocalIn(s,n); ok { return out }
            util.Violation("unmatched specification in scoped wellDefSpec: "+n.String())
            return nil
        })
}

type scopedReadyStmtRules struct {
    returns *scopedReturnStatement
    rules []sourcebase.ScopedPartial[ast.PActualStatement,[]sourcebase.Message]
}

func newScopedReadyStmtRules(o *scopedLocalTypingOwner,d *sourcebase.Decorators[ast.PNode],parent scopedNodeRelation,
    expr *scopedExprSafety,contextual *scopedContextualType,
) scopedReadyStmtRules {
    decl:=newScopedDeclarationStatement(o,d)
    jumps:=newScopedJumpStatement(o.enclosingSlice,expr.critical)
    // Use the identical critical/proof/result-root caches already owned by
    // expression safety and contextual typing.
    returns:=&scopedReturnStatement{o:o,critical:expr.critical,proof:contextual.proof,root:contextual.root}
    return scopedReadyStmtRules{returns:returns,rules:[]sourcebase.ScopedPartial[ast.PActualStatement,[]sourcebase.Message]{
        decl.localIn, o.scopedPlainAssignmentLocalIn,o.scopedCompoundAssignmentLocalIn,
        o.scopedSwitchStatementLocalIn,o.scopedOrdinaryForLocalIn,o.scopedRangeStatementLocalIn,
        o.scopedSelectStatementLocalIn,returns.localIn,jumps.localIn,
        func(s *sourcebase.AttributeScope,n ast.PActualStatement) ([]sourcebase.Message,bool) {
            if _,ok:=n.(*ast.PCritical); !ok { return nil,false }
            // Query the shared critical owner only during evaluation.
            return o.requireGhostOwner().critical.localIn(s,n)
        },
    }}
}
func (r scopedReadyStmtRules) LocalIn(s *sourcebase.AttributeScope,n ast.PActualStatement) ([]sourcebase.Message,bool) {
    for _,rule:=range r.rules {
        if out,ok:=rule(s,n); ok { return out,true }
    }
    return nil,false
}
