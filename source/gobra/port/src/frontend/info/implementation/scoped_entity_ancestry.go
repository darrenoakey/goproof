// Pinned Enclosing.scala:60 and :88: two distinct inclusive Down attributes.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

type scopedEntityAncestry struct {
    pkg *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PPackage]]
    proof *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PClosureImplProof]]
}

func newScopedEntityAncestry(d *sourcebase.Decorators[ast.PNode]) *scopedEntityAncestry {
    return &scopedEntityAncestry{
        pkg: sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.PPackage,bool) {
            v,found:=n.(*ast.PPackage)
            return v,found
        }),
        proof: sourcebase.ScopedDownOpt(d,nodeReceiver[ast.PNode],func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.PClosureImplProof,bool) {
            v,found:=n.(*ast.PClosureImplProof)
            return v,found
        }),
    }
}

func (a *scopedEntityAncestry) PackageIn(s *sourcebase.AttributeScope,n ast.PNode) (*ast.PPackage,bool) {
    r:=a.pkg.ApplyIn(s,n)
    return r.Value,r.Defined
}

func (a *scopedEntityAncestry) ClosureProofIn(s *sourcebase.AttributeScope,n ast.PNode) (*ast.PClosureImplProof,bool) {
    r:=a.proof.ApplyIn(s,n)
    return r.Value,r.Defined
}
