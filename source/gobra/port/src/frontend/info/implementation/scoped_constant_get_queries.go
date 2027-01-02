// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar constSpecD Option.get at the original selected cache.
// BigInt public defensive numerical projection remains a boundary.
package implementation
import(
    "math/big"
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)
func(t *TypeInfoImpl)ScopedBoolConstantGetIn(s *sourcebase.AttributeScope,n ast.PExpression)bool{
    q:=t.scopedTypeQueriesIn(s)
    return q.owner.boolConstantEvaluationSourceIn(s,n).Get()
}
func(t *TypeInfoImpl)ScopedIntConstantGetIn(s *sourcebase.AttributeScope,n ast.PExpression)*big.Int{
    q:=t.scopedTypeQueriesIn(s)
    return new(big.Int).Set(q.owner.constants.intConstantEvaluationSourceIn(s,n).Get())
}
func(t *TypeInfoImpl)ScopedStringConstantGetIn(s *sourcebase.AttributeScope,n ast.PExpression)util.GoString{
    q:=t.scopedTypeQueriesIn(s)
    return q.owner.additionalConstants.strings.ApplyIn(s,n).Get()
}
func(t *TypeInfoImpl)ScopedPermConstantPairGetIn(s *sourcebase.AttributeScope,n ast.PExpression)(*big.Int,*big.Int){
    q:=t.scopedTypeQueriesIn(s)
    option:=q.owner.additionalConstants.permissions.ApplyIn(s,n)
    // Original constValue.get._1, then independent constValue.get._2.
    numerator:=new(big.Int).Set(option.Get().numerator)
    denominator:=new(big.Int).Set(option.Get().denominator)
    return numerator,denominator
}
