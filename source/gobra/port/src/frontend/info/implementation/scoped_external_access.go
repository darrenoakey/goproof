// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: TypeInfoImpl.scala:118-145 (Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06).
// Dormant actual source product comparison for the owner's retained
// externallyAccessedMembers vector. Unknown source products stay technical.
package implementation

import (
    "reflect"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

// This is an infrastructure failure, not an isUsed=false result or a
// source-level diagnostic. Unknown comparisons never append a duplicate.
type scopedExternalAccessProductUnavailable struct{}
func (*scopedExternalAccessProductUnavailable) Error() string {
    return "scoped external access requires supported source representative equality"
}

// The actual source vector is Vector[PNode], not Vector[PMember].
// externalRegular can return SingleConstant (PConstSpec), DomainFunction
// (PDomainFunction), AdtClause (PAdtClause), and method-like lookups can
// store PMethodSig/PMPredicateSig, besides ordinary top-level members
// and the built-in owner's retained PPackage. These are actual source
// product cases in the reviewed frontend comparator. Do not reconstruct
// an old restricted descriptor or eagerly inspect nested fields when
// structural equality itself would short-circuit.
func externalAccessProductEqual(stored,incoming ast.PNode) (bool,bool) {
    return ast.ScopedAstExactProductEqual(stored,incoming)
}

// This is the actual selected source Vector0 or a fresh immutable
// append result. The preexisting native TypeInfo field is a projection,
// not the source Vector's identity. No prefix backing-tree claim.
type sourceExternalAccessCell struct{nodes []ast.PNode}
type sourceExternalAccessVector struct{
    identity any
    cell *sourceExternalAccessCell
}
func sourceExternalAccessRef(a,b ast.PNode)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Type()==y.Type()&&x.Kind()==reflect.Pointer&&
        !x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func(v sourceExternalAccessVector)nodes()[]ast.PNode{
    if v.cell==nil{return nil}
    return v.cell.nodes
}
func(v sourceExternalAccessVector)matchesProjection(native []ast.PNode)bool{
    if v.cell==nil{return v.identity==ast.SourceCanonicalVector0Reference()&&len(native)==0}
    if v.identity!=v.cell||len(v.cell.nodes)==0||len(native)!=len(v.cell.nodes){return false}
    for i,n:=range v.cell.nodes{if !sourceExternalAccessRef(n,native[i]){return false}}
    return true
}
func(v sourceExternalAccessVector)appended(n ast.PNode)sourceExternalAccessVector{
    if !sourceExternalAccessRef(n,n){panic(&scopedExternalAccessProductUnavailable{})}
    nodes:=make([]ast.PNode,len(v.nodes())+1)
    copy(nodes,v.nodes())
    nodes[len(nodes)-1]=n
    cell:=&sourceExternalAccessCell{nodes:nodes}
    return sourceExternalAccessVector{identity:cell,cell:cell}
}

// Caller holds this exact owner's accessMu. The original contains reads
// stored == incoming, stopping at the first equality. Mixing the ordinary
// native mutation path is a technical boundary, not a source adoption.
func (i *scopedImportEnvironment) externallyAccessedContains(n ast.PNode) bool {
    if !i.sourceExternalAccess.matchesProjection(i.t.externallyAccessed){panic(&scopedExternalAccessProductUnavailable{})}
    for _,stored:=range i.sourceExternalAccess.nodes() {
        equal,known:=externalAccessProductEqual(stored,n)
        if !known { panic(&scopedExternalAccessProductUnavailable{}) }
        if equal { return true }
    }
    return false
}
func (i *scopedImportEnvironment) registerExternallyAccessedEntityIn(s *sourcebase.AttributeScope,r st.Regular) st.Regular {
    if s==nil { panic("scoped external access requires its actual scope") }
    // Lookup has already finished. Hold only the shared metadata monitor;
    // no owner/attribute queries are performed under it. The source's Rep
    // accessor is a field projection. This avoids reversing the lock order
    // of owner lazy initialization and attribute evaluation.
    i.accessMu.Lock()
    defer i.accessMu.Unlock()
    if !i.externallyAccessedContains(r.Rep()) {
        // The second original r.rep is demanded only on absent; publish
        // the new immutable Vector and its independent native projection.
        result:=i.sourceExternalAccess.appended(r.Rep())
        projection:=append([]ast.PNode(nil),result.nodes()...)
        i.sourceExternalAccess=result
        i.t.externallyAccessed=projection
    }
    return r
}

// Eventual scoped isUsed entry. The normal legacy IsUsed remains unchanged
// because the scoped owner and ordinary owner are not yet a released mode.
func (t *TypeInfoImpl) ScopedIsUsedIn(s *sourcebase.AttributeScope,m ast.PMember) bool {
    if s==nil { panic("scoped external access requires its actual scope") }
    i:=t.requireScopedOwner().imports
    if i==nil||i.t!=t { panic("scoped external access requires the actual owner") }
    i.accessMu.Lock()
    defer i.accessMu.Unlock()
    return i.externallyAccessedContains(m)
}
