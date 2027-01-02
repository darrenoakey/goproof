// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: TypeInfo.scala, ExternalTypeInfo.scala; concrete Desugar.scala
// query sites at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    "math/big"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/theory"
    "gobra-direct/util"
)

// The concrete synchronous lowering caller supplies the actual scope and
// concrete declaring owner for each query. Their already-retained source
// bodies live in scopedTypeQueryView; no new cache, context view storage,
// published TypeInfo facade, legacy fallback, or operation is created.
// ExprTypeIn, SymbTypeIn, MiscTypeIn, DeclaredSymbTypeIn, and the Boolean
// and integer constant evaluation queries already have direct entries.
func (t *TypeInfoImpl) ScopedTypOfIdIn(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Type {
    return t.scopedTypeQueriesIn(s).TypOfId(n)
}

func (t *TypeInfoImpl) ScopedTypOfExprOrTypeIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType) st.Type {
    return t.scopedTypeQueriesIn(s).TypOfExprOrType(n)
}

func (t *TypeInfoImpl) ScopedResolveIn(s *sourcebase.AttributeScope,n ast.PExpressionOrType) (ap.Pattern,bool) {
    return t.scopedTypeQueriesIn(s).Resolve(n)
}

func (t *TypeInfoImpl) ScopedRegularIn(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Regular {
    return t.scopedTypeQueriesIn(s).Regular(n)
}

func (t *TypeInfoImpl) ScopedIsDefIn(s *sourcebase.AttributeScope,n *ast.PIdnUnk) bool {
    return t.scopedTypeQueriesIn(s).IsDef(n)
}

func (t *TypeInfoImpl) ScopedAddressabilityIn(s *sourcebase.AttributeScope,n ast.PExpression) theory.Addressability {
    return t.scopedTypeQueriesIn(s).Addressability(n)
}

func (t *TypeInfoImpl) ScopedAddressableVarIn(s *sourcebase.AttributeScope,n ast.PIdnNode) theory.Addressability {
    return t.scopedTypeQueriesIn(s).AddressableVar(n)
}

func (t *TypeInfoImpl) ScopedIsPureExpressionIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
    return t.scopedTypeQueriesIn(s).IsPureExpression(n)
}

func (t *TypeInfoImpl) ScopedIsEffectfulConversionIn(s *sourcebase.AttributeScope,n *ap.Conversion) bool {
    return t.scopedTypeQueriesIn(s).IsEffectfulConversion(n)
}

func (t *TypeInfoImpl) ScopedEvalIntOrFailIn(s *sourcebase.AttributeScope,n ast.PExpression) *big.Int {
    return t.scopedTypeQueriesIn(s).EvalIntOrFail(n)
}

func (t *TypeInfoImpl) ScopedKeyElementIndicesIn(s *sourcebase.AttributeScope,elems []*ast.PKeyedElement) []*big.Int {
    return t.scopedTypeQueriesIn(s).KeyElementIndices(elems)
}

func (t *TypeInfoImpl) ScopedStringConstantEvaluationIn(s *sourcebase.AttributeScope,n ast.PExpression) (util.GoString,bool) {
    return t.scopedTypeQueriesIn(s).StringConstantEvaluation(n)
}

func (t *TypeInfoImpl) ScopedPermConstantEvaluationIn(s *sourcebase.AttributeScope,n ast.PExpression) (*big.Int,*big.Int,bool) {
    return t.scopedTypeQueriesIn(s).PermConstantEvaluation(n)
}
