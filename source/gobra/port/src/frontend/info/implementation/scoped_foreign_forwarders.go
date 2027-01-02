// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Production forwarding for the pinned Gobra declaration-owner contract.
package implementation

import (
    "math/big"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

var (
    _ scopedSymbolContext = (*TypeInfoImpl)(nil)
    _ scopedIdContext = (*TypeInfoImpl)(nil)
    _ scopedDeclarationContext = (*TypeInfoImpl)(nil)
    _ scopedUnderlyingContext = (*TypeInfoImpl)(nil)
    _ scopedConstantContext = (*TypeInfoImpl)(nil)
    _ scopedBoolConstantContext = (*TypeInfoImpl)(nil)
    _ scopedLocalMemberSetContext = (*TypeInfoImpl)(nil)
    _ scopedInterfaceMethodContext = (*TypeInfoImpl)(nil)
    _ scopedMemberReceiver = (*TypeInfoImpl)(nil)
    _ scopedEmbeddedContext = (*TypeInfoImpl)(nil)
    _ scopedStructDefContext = (*TypeInfoImpl)(nil)
    _ scopedExternalRegularContext = (*TypeInfoImpl)(nil)
)

// scopedOwner is assigned once by the final concrete constructor, before
// the TypeInfoImpl is published to reporters or dependency caches. This
// accessor does not initialize, select a fallback, or start another scope.
func (t *TypeInfoImpl) requireScopedOwner() *scopedLocalTypingOwner {
    if t.scopedOwner == nil {
        panic("Gobra TypeInfo scoped owner was not published by its constructor")
    }
    return t.scopedOwner
}

func (t *TypeInfoImpl) ExternalRegularSourceIn(s *sourcebase.AttributeScope,id ast.PIdnNode) ast.SourceAstOption[st.Regular] {
    return t.requireScopedOwner().imports.ExternalRegularSourceIn(s,id)
}
func (t *TypeInfoImpl) ExternalRegularIn(s *sourcebase.AttributeScope,id ast.PIdnNode) (st.Regular,bool) {
    return t.requireScopedOwner().imports.ExternalRegularIn(s,id)
}

func (t *TypeInfoImpl) SymbTypeIn(s *sourcebase.AttributeScope,n ast.PType) st.Type {
    return t.requireScopedOwner().SymbTypeIn(s, n)
}

func (t *TypeInfoImpl) ExprTypeIn(s *sourcebase.AttributeScope,n ast.PExpression) st.Type {
    return t.requireScopedOwner().ExprTypeIn(s, n)
}

func (t *TypeInfoImpl) MiscTypeIn(s *sourcebase.AttributeScope,n ast.PMisc) st.Type {
    return t.requireScopedOwner().MiscTypeIn(s, n)
}

func (t *TypeInfoImpl) DeclaredSymbTypeIn(s *sourcebase.AttributeScope,n ast.PTypeDecl) *st.DeclaredT {
    return t.requireScopedOwner().DeclaredSymbTypeIn(s, n)
}

func (t *TypeInfoImpl) AdtClauseSymbTypeIn(s *sourcebase.AttributeScope,n *ast.PAdtClause) *st.AdtClauseT {
    return t.requireScopedOwner().AdtClauseSymbTypeIn(s, n)
}

func (t *TypeInfoImpl) UnderlyingTypeWithCtxPIn(s *sourcebase.AttributeScope,n ast.PType) scopedUnderlyingResult {
    return t.requireScopedOwner().UnderlyingTypeWithCtxPIn(s, n)
}

func(t *TypeInfoImpl)intConstantEvaluationSourceIn(s *sourcebase.AttributeScope,n ast.PExpression)ast.SourceAstOption[*big.Int]{
    return t.requireScopedOwner().constants.intConstantEvaluationSourceIn(s,n)
}
func (t *TypeInfoImpl) IntConstantEvaluationIn(s *sourcebase.AttributeScope,n ast.PExpression) (*big.Int,bool) {
    return t.requireScopedOwner().IntConstantEvaluationIn(s, n)
}

func(t *TypeInfoImpl)boolConstantEvaluationSourceIn(s *sourcebase.AttributeScope,n ast.PExpression)ast.SourceAstOption[bool]{
    return t.requireScopedOwner().boolConstantEvaluationSourceIn(s,n)
}
func (t *TypeInfoImpl) BoolConstantEvaluationIn(s *sourcebase.AttributeScope,n ast.PExpression) (bool,bool) {
    return t.requireScopedOwner().BoolConstantEvaluationIn(s, n)
}

func (t *TypeInfoImpl) LocalMemberSetIn(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
    return t.requireScopedOwner().LocalMemberSetIn(s, t)
}

func (t *TypeInfoImpl) LocalInterfaceMethodSetIn(s *sourcebase.AttributeScope,t *st.InterfaceT) scopedMethodSet {
    return t.requireScopedOwner().LocalInterfaceMethodSetIn(s, t)
}

func (t *TypeInfoImpl) TryAddressableMethodLikeLookupIn(s *sourcebase.AttributeScope,t st.Type,id *ast.PIdnUse) scopedLookup[st.TypeMember] {
    return t.requireScopedOwner().TryAddressableMethodLikeLookupIn(s, t, id)
}

func (t *TypeInfoImpl) TryNonAddressableMethodLikeLookupIn(s *sourcebase.AttributeScope,t st.Type,id *ast.PIdnUse) scopedLookup[st.TypeMember] {
    return t.requireScopedOwner().TryNonAddressableMethodLikeLookupIn(s, t, id)
}

func (t *TypeInfoImpl) CreateFieldIn(s *sourcebase.AttributeScope,n *ast.PFieldDecl) *st.Field {
    return t.requireScopedOwner().CreateFieldIn(s, n)
}

func (t *TypeInfoImpl) CreateEmbbedIn(s *sourcebase.AttributeScope,n *ast.PEmbeddedDecl) *st.Embbed {
    return t.requireScopedOwner().CreateEmbbedIn(s, n)
}
