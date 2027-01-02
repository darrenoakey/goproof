// Pinned Gobra TypeInfo.scala memberSet/getMember/interfaceImplementations/
// missingImplProofs, MemberResolution.scala, Implements.scala and
// Errors.scala. Actual admitted scoped query projections, never a legacy
// native map, a separate Errors computation, or an activated public facade.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    inf "gobra-direct/frontend/info"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/frontend/sourcebase"
)

// The actual receiver context and member-set attribute belong to the
// existing retained source owner. The immutable prepared result keeps its
// source collection order; returning an ordinary native map is not parity.
func (q scopedTypeQueryView) MemberSet(t st.Type) scopedMethodSet {
    return q.owner.methodSets.MemberSetIn(q.scope,t)
}

// Source TypeInfo.getMember = memberSet(t).lookupWithPath(name). A normal
// absent key is None; unknown source value/lookup is a technical failure,
// never a silently missing member.
func(q scopedTypeQueryView) GetMemberSource(t st.Type,name string)ast.SourceAstOption[*resolution.SourceMemberPathPair]{
    o,known:=q.MemberSet(t).PrepareLookupWithSourcePath(name)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"TypeInfo.getMember"})}
    return o
}
func (q scopedTypeQueryView) GetMember(t st.Type,name string) (st.TypeMember,[]resolution.MemberPath,bool) {
    o:=q.GetMemberSource(t,name)
    if o.IsEmpty(){return nil,nil,false}
    p:=o.Get()
    return p.Member().(st.TypeMember),p.PathValues(),true
}

// Actual source required/guaranteed Set union and groupMap on this owner.
// A caller that uses the checked explicit-scope API can handle unknown
// separately; this TypeInfo source projection treats it as unavailable.
func (q scopedTypeQueryView) InterfaceImplementations() scopedInterfaceImplementationMap {
    result,known:=q.owner.preparedInterfaceImplementationsIn()
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"TypeInfo.interfaceImplementations"})}
    return result
}

// Source missingImplProofs is the second projection of the single shared
// lazy (errors,missingImplProofs), including an original empty vector on
// ordinary validation failure. Never run finish a second time or treat a
// port-coverage failure as the source empty vector.
func (q scopedTypeQueryView) sourceMissingImplProofs() SourceMissingProofVector {
    if q.owner.checkErrors==nil{panic(scopedReceiverCollectionUnavailable{stage:"TypeInfo.missingImplProofs owner"})}
    result:=q.owner.checkErrors.ResultIn(q.scope)
    if result.unresolved{panic(scopedReceiverCollectionUnavailable{stage:"TypeInfo.missingImplProofs evidence"})}
    return result.missing
}
func(q scopedTypeQueryView)MissingImplProofs()[]inf.MissingImplProof{
    v:=q.sourceMissingImplProofs()
    var out []inf.MissingImplProof
    for i:=0;i<v.Len();i++{out=append(out,v.At(i))}
    return out
}
func(t *TypeInfoImpl)ScopedSourceMissingImplProofsIn(s *sourcebase.AttributeScope)SourceMissingProofVector{
    return t.scopedTypeQueriesIn(s).sourceMissingImplProofs()
}

// Future Desugar consumers provide the request's existing AttributeScope.
// These exact source queries do not install a factory, select a generation,
// or expose a scope-retaining object in the ordinary TypeInfo.
func (t *TypeInfoImpl) ScopedMemberSetIn(s *sourcebase.AttributeScope,typ st.Type) scopedMethodSet {
    return t.scopedTypeQueriesIn(s).MemberSet(typ)
}
func (t *TypeInfoImpl) ScopedGetMemberIn(s *sourcebase.AttributeScope,typ st.Type,name string) (st.TypeMember,[]resolution.MemberPath,bool) {
    return t.scopedTypeQueriesIn(s).GetMember(typ,name)
}
func (t *TypeInfoImpl) ScopedMissingImplProofsIn(s *sourcebase.AttributeScope) []inf.MissingImplProof {
    return t.scopedTypeQueriesIn(s).MissingImplProofs()
}
