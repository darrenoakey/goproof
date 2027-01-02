// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// AstPattern.scala44,109 and AmbiguityResolution.scala120–121 use the
// actual PInvoke.args Vector in the pattern, not a new argument vector.
package pattern

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "reflect"
)

type sourceCallArgsWitness struct {
    owner any
    target any
    args ast.SourceInvokeArgsVector
}

// Only native concrete pointer identity is used to verify the projection
// of an existing witness. No structural equality, source hash, getter or
// arbitrary native slice is used to create the retained Vector.
func sameSourceCallOccurrence(a,b any)bool {
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid() && y.IsValid() && x.Type()==y.Type() &&
        x.Kind()==reflect.Pointer && !x.IsNil() && !y.IsNil() && x.Pointer()==y.Pointer()
}
func(w sourceCallArgsWitness) bound(owner,target any,values []ast.PExpression)(ast.SourceInvokeArgsVector,bool){
    if w.owner==nil || !sameSourceCallOccurrence(w.owner,owner) ||
        !sameSourceCallOccurrence(w.target,target) {
        return ast.SourceInvokeArgsVector{},false
    }
    if w.args.Len()!=len(values){return ast.SourceInvokeArgsVector{},false}
    for i,v:=range values {
        if !sameSourceCallOccurrence(w.args.At(i),v) {return ast.SourceInvokeArgsVector{},false}
    }
    return w.args,true
}

func NewScopedSourceFunctionCall(callee FunctionKind,args ast.SourceInvokeArgsVector)*FunctionCall {
    c:=NewFunctionCall(callee,args.Values())
    c.sourceArgs=sourceCallArgsWitness{owner:c,target:callee,args:args}
    return c
}
func(c *FunctionCall)ScopedSourceArgs()(ast.SourceInvokeArgsVector,bool){
    if c==nil{return ast.SourceInvokeArgsVector{},false}
    return c.sourceArgs.bound(c,c.Callee,c.args)
}
func NewScopedSourcePredicateCall(callee PredicateKind,args ast.SourceInvokeArgsVector)*PredicateCall {
    c:=NewPredicateCall(callee,args.Values())
    c.sourceArgs=sourceCallArgsWitness{owner:c,target:callee,args:args}
    return c
}
func(c *PredicateCall)ScopedSourceArgs()(ast.SourceInvokeArgsVector,bool){
    if c==nil{return ast.SourceInvokeArgsVector{},false}
    return c.sourceArgs.bound(c,c.Predicate,c.Args)
}

// AstPattern.scala47,121; AmbiguityResolution.scala119,122.
// Constructor order at actual caller: expression, original args
// Vector, then spec.get or repeated typed expression.
func NewScopedSourceClosureCall(callee ast.PExpression,args ast.SourceInvokeArgsVector,spec *ast.PClosureSpecInstance)*ClosureCall{
    c:=NewClosureCall(callee,spec,args.Values())
    c.sourceArgs=sourceCallArgsWitness{owner:c,target:callee,args:args}
    c.sourceSpec=spec
    return c
}
func(c *ClosureCall)ScopedSourceArgs()(ast.SourceInvokeArgsVector,bool){
    if c==nil||!sameSourceCallOccurrence(c.sourceSpec,c.Spec){return ast.SourceInvokeArgsVector{},false}
    return c.sourceArgs.bound(c,c.Callee,c.args)
}
func NewScopedSourcePredExprInstance(base ast.PExpression,args ast.SourceInvokeArgsVector,typ *st.PredT)*PredExprInstance{
    c:=NewPredExprInstance(base,args.Values(),typ)
    c.sourceArgs=sourceCallArgsWitness{owner:c,target:base,args:args}
    c.sourceType=typ
    return c
}
func(c *PredExprInstance)ScopedSourceArgs()(ast.SourceInvokeArgsVector,bool){
    if c==nil||!sameSourceCallOccurrence(c.sourceType,c.Typ){return ast.SourceInvokeArgsVector{},false}
    return c.sourceArgs.bound(c,c.Base,c.Args)
}
