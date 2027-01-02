// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/internal/utility/Nodes.scala and the trait Node of
// ast/internal/Node.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Scala walks productIterator (constructor arguments, then tuples, Options and
// Iterables). Go has no productIterator; this walks reflect fields of the structs in
// this package in declaration order, which is the Scala constructor order. Non-node
// values that are structs of other packages (e.g. big.Int) are not descended, as Scala's
// non-Product values are not.
package internal

import (
    "math/big"
	"reflect"

	"gobra-direct/reporting"
)

var internalPkgPath = reflect.TypeOf(nodeMarker{}).PkgPath()

// Subnodes mirrors Nodes.scala: first-list productIterator, then
// extractChildren matches Node before Iterable and non-Node Product.
// Traverse each actual constructor argument, not derived private state,
// metadata in the second list or an arbitrary Go struct.
func Subnodes(n Node) []Node {
    var out []Node
    for _,v:=range Children(n){out=extractSourceNodeChildren(out,v)}
    return out
}
func extractSourceNodeChildren(out []Node,v reflect.Value)[]Node{
    if !v.IsValid(){return out}
    if (v.Kind()==reflect.Pointer||v.Kind()==reflect.Interface)&&v.IsNil(){return out}
    if v.CanInterface(){
        switch x:=v.Interface().(type){
        case Node:
            if !isNilNode(x){out=append(out,x)}
            return out
        case SourceIndexedExprMap:
            // The source BigInt key contributes no internal Node.
            for _,entry:=range x.SourceEntries(){out=extractSourceNodeChildren(out,reflect.ValueOf(entry.Value))}
            return out
        case SourceClosureParamMap:
            // The source Int key contributes no internal Node.
            for _,entry:=range x.SourceEntries(){out=extractSourceNodeChildren(out,reflect.ValueOf(entry.Value))}
            return out
        case ExprOpt:
            if x.Defined{return extractSourceNodeChildren(out,reflect.ValueOf(x.Value))}
            return out
        case AssertionOpt:
            if x.Defined{return extractSourceNodeChildren(out,reflect.ValueOf(x.Value))}
            return out
        case StmtOpt:
            if x.Defined{return extractSourceNodeChildren(out,reflect.ValueOf(x.Value))}
            return out
        case TerminationMeasureOpt:
            if x.Defined{return extractSourceNodeChildren(out,reflect.ValueOf(x.Value))}
            return out
        case SourceStructFieldsVector:
            for _,field:=range x.Values(){out=extractSourceNodeChildren(out,reflect.ValueOf(field))}
            return out
        case Type:
            // Types are Products but not internal Nodes. StructT and
            // AdtClauseT can expose actual Field Nodes through the first list.
            _,fields,known:=scopedSourceTypeProduct(x)
            if !known{panic("source Subnodes Type product unavailable")}
            for _,f:=range fields{out=extractSourceNodeChildren(out,reflect.ValueOf(f))}
            return out
        case struct{F0 Expr;F1 Expr}:
            // MathMapLit/NewMapLit ordered tuple Seq.
            out=extractSourceNodeChildren(out,reflect.ValueOf(x.F0))
            return extractSourceNodeChildren(out,reflect.ValueOf(x.F1))
        case struct{F0 Expr;F1 *ParameterIn}:
            // FunctionLit/PureFunctionLit captured Vector of Tuple2.
            out=extractSourceNodeChildren(out,reflect.ValueOf(x.F0))
            return extractSourceNodeChildren(out,reflect.ValueOf(x.F1))
        case struct{F0 string;F1 Expr;F2 bool}:
            // StructTExpr fields Vector of Tuple3; scalars do not contain Nodes.
            return extractSourceNodeChildren(out,reflect.ValueOf(x.F1))
        case *LookupTable:
            // Source LookupTable is an ordinary class, not Product/Iterable.
            return out
        }
    }
    switch v.Kind(){
    case reflect.Interface:
        return extractSourceNodeChildren(out,v.Elem())
    case reflect.Slice,reflect.Array:
        // Actual source Vector/Seq projected element order. This does
        // not claim occurrence identity for the native slice.
        for i:=0;i<v.Len();i++{out=extractSourceNodeChildren(out,v.Index(i))}
    case reflect.Map:
        // All actual source internal AST Maps use the two retained
        // typed carriers above, never arbitrary native map iteration.
        panic("source Subnodes Map representation unavailable")
    }
    // Other actual first-list scalar and foreign Product values,
    // including metadata, annotation, numeric/key types, contain no
    // internal Node under the pinned source constructor domain.
    return out
}

// NodeInfo mirrors Node.info for any node: every internal node carries Info.
func NodeInfo(n Node) reporting.ParserInfo { return n.GetInfo() }

// GlobalConstEqual mirrors the case-class equality of GlobalConst.Val(id, typ)(info):
// the second-list source info is not part of Scala equality.
func GlobalConstEqual(a,b GlobalConst)bool{return sourceInternalNodeValueEqual(a,b)}

// The actual source == over case-class first lists. Unknown nested
// structural values cannot become false inequality, pointer identity,
// or equality of their printed names.
func sourceInternalNodeValueEqual(a,b Node)bool{
    if isNilNode(a)||isNilNode(b){return isNilNode(a)&&isNilNode(b)}
    equal,known:=ScopedCGNodeEqual(a,b)
    if !known{panic("source internal Node equality unavailable")}
    return equal
}

// UndefinedInfo mirrors `def undefinedInfo: Boolean = info == Source.Parser.Unsourced`.
func UndefinedInfo(n Node) bool { return n.GetInfo() == reporting.ParserUnsourcedSingleton }

// Actual Visitor.scala118–119: existsDefined(parent,subs) {
// case found if found == toFind && found != parent => }.
// Retain the original parent through the entire pre-order query.
func HasSubnode(parent,toFind Node)bool{
    return sourceInternalNodeExists(parent,func(found Node)bool{
        return sourceInternalNodeValueEqual(found,toFind)&&!sourceInternalNodeValueEqual(found,parent)
    })
}
func sourceInternalNodeExists(n Node,predicate func(Node)bool)bool{
    if predicate(n){return true}
    for _,s:=range Subnodes(n){
        if sourceInternalNodeExists(s,predicate){return true}
    }
    return false
}

// Foreach mirrors `def foreach[A](f: Node => A)`: apply f to n and all its sub-nodes,
// pre-order (Visitor.visit).
func Foreach(n Node, f func(Node)) {
	f(n)
	for _, s := range Subnodes(n) {
		Foreach(s, f)
	}
}

// NodeContains mirrors Node.scala104–106's stable identifier pattern.
// Scala stable identifier r matches v exactly when r == v.
func NodeContains(node,n Node)bool{
    return sourceInternalNodeExists(node,func(found Node)bool{
        return sourceInternalNodeValueEqual(n,found)
    })
}

// DeepCollect mirrors Visitor.deepCollect: evaluate descendants before their parent,
// but place the parent's collected value before the descendant results.
func DeepCollect[A any](n Node,isDefinedAt func(Node)bool,apply func(Node)A)[]A{
    return ReduceTree[[]A](n,func(node Node,children [][]A)[]A{
        var out []A
        // Visitor.scala142 uses isDefinedAt, then invokes the source PF
        // apply, after the recursive reduction of every child.
        if isDefinedAt(node){out=append(out,apply(node))}
		for _, child := range children {
			out = append(out, child...)
		}
		return out
	})
}

// ShallowCollect mirrors Visitor.shallowCollect(Seq(this), subnodes): start at n,
// and descend only where f is undefined.
func ShallowCollect[A any](n Node, f func(Node) (A, bool)) []A {
	if v, ok := f(n); ok {
		return []A{v}
	}
	var out []A
	for _, s := range Subnodes(n) {
		out = append(out, ShallowCollect(s, f)...)
	}
	return out
}

// ReduceTree mirrors `def reduceTree[A](f: (Node, Seq[A]) => A)`: bottom-up reduction,
// children first (Visitor.reduceTree).
func ReduceTree[A any](n Node, f func(Node, []A) A) A {
	subs := Subnodes(n)
	results := make([]A, len(subs))
	for i, s := range subs {
		results[i] = ReduceTree(s, f)
	}
	return f(n, results)
}

// Iterator mirrors `def iterator: Iterator[Node]`: all nodes of the sub-tree of n,
// pre-order (the Scala builds a queue by foreach).
func Iterator(n Node) []Node {
	var out []Node
	Foreach(n, func(x Node) { out = append(out, x) })
	return out
}

// Transform mirrors SlimStrategy and its actual Rule.execute:
// the source PF's isDefinedAt precedes its apply. Callers retain their
// original apply-side case matching/guard rather than caching a guard
// side effect or evaluating the body in isDefinedAt.
func Transform(n Node,isDefinedAt func(Node)bool,apply func(Node)Node)Node{
    if isDefinedAt==nil||apply==nil||isNilNode(n){return n}
    return transformNode(n,func(x Node)(Node,bool){
        if !isDefinedAt(x){return nil,false}
        return apply(x),true
    })
}
func transformNode(n Node,pre func(Node)(Node,bool))Node{
    if isNilNode(n){return n}
    mapped,defined:=pre(n)
    if defined{
        if !sameNode(n,mapped){return mapped}
        n=mapped
    }
    // Strategy.scala547–552 always maps children's source collection
    // and calls withChildren, even if no distinct child was supplied.
    children:=Children(n)
    for i,child:=range children{children[i]=transformValue(child,pre)}
    return WithChildren(n,children,false)
}

// Assign one rewritten component to its actual native projection.
// Source tuples and options below have specific admitted field types;
// no general reflection conversion or pointer identity law is inferred.
func sourceRewriteProjectedField(dst,src reflect.Value){
    if !src.IsValid(){dst.Set(reflect.Zero(dst.Type()));return}
    if !src.Type().AssignableTo(dst.Type()){panic("source Transform replacement not assignable")}
    dst.Set(src)
}
func sourceRewriteTupleOrSome(v reflect.Value,indices []int,pre func(Node)(Node,bool))reflect.Value{
    result:=reflect.New(v.Type()).Elem()
    result.Set(v)
    for _,i:=range indices{
        sourceRewriteProjectedField(result.Field(i),transformValue(v.Field(i),pre))
    }
    return result
}
func transformValue(v reflect.Value,pre func(Node)(Node,bool))reflect.Value{
    if !v.IsValid(){return v}
    if (v.Kind()==reflect.Pointer||v.Kind()==reflect.Interface)&&v.IsNil(){return v}
    if v.CanInterface(){
        switch x:=v.Interface().(type){
        case SourceIndexedExprMap:
            // Actual scalar BigInt key unchanged, values recurse in
            // source iterator order through the retained Map factory.
            next,known:=x.MapValues(func(_ *big.Int,value Expr)(Expr,bool){
                updated:=transformNode(value,pre)
                if isNilNode(updated){return nil,true}
                expr,ok:=updated.(Expr);return expr,ok
            })
            if !known{panic("source indexed expression Map transform unavailable")}
            return reflect.ValueOf(next)
        case SourceClosureParamMap:
            next,known:=x.MapValues(func(_ int32,value Expr)(Expr,bool){
                updated:=transformNode(value,pre)
                if isNilNode(updated){return nil,true}
                expr,ok:=updated.(Expr);return expr,ok
            })
            if !known{panic("source ClosureSpec parameter Map transform unavailable")}
            return reflect.ValueOf(next)
        case struct{F0 Expr;F1 Expr}:
            return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0,1},pre)
        case struct{F0 Expr;F1 *ParameterIn}:
            return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0,1},pre)
        case struct{F0 string;F1 Expr;F2 bool}:
            return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0,1,2},pre)
        case ExprOpt:
            if x.Defined{return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0},pre)}
            return v
        case AssertionOpt:
            if x.Defined{return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0},pre)}
            return v
        case StmtOpt:
            if x.Defined{return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0},pre)}
            return v
        case TerminationMeasureOpt:
            if x.Defined{return sourceRewriteTupleOrSome(reflect.ValueOf(x),[]int{0},pre)}
            return v
        case Node:
            updated:=transformNode(x,pre)
            if isNilNode(updated){return reflect.Zero(v.Type())}
            result:=reflect.ValueOf(updated)
            if !result.Type().AssignableTo(v.Type()){panic("Transform: replacement is not assignable to its AST field")}
            return result
        case Type:
            // Unlike Nodes.subnodes, Strategy.rewriteInnermost does
            // not recurse into arbitrary Product. Source Type is not
            // Rewritable, Tuple2..5, Some, Left/Right, Map or Iterable.
            return v
        case *LookupTable:return v
        }
    }
    switch v.Kind(){
    case reflect.Interface:return transformValue(v.Elem(),pre)
    case reflect.Slice:
        if v.IsNil(){return v} // native projection of empty source Seq
        result:=reflect.MakeSlice(v.Type(),v.Len(),v.Len())
        for i:=0;i<v.Len();i++{
            sourceRewriteProjectedField(result.Index(i),transformValue(v.Index(i),pre))
        }
        return result
    case reflect.Map:
        panic("source Transform Map representation unavailable")
    }
    // Source case value => value. Arbitrary non-Node Products and
    // native pointers are not descended. Native Seq/Option/Tuple
    // projection above does not claim source occurrence identity.
    return v
}

func isNilNode(n Node) bool {
	if n == nil {
		return true
	}
	v := reflect.ValueOf(n)
	return (v.Kind() == reflect.Pointer || v.Kind() == reflect.Interface) && v.IsNil()
}

func sameNode(a, b Node) bool {
	if isNilNode(a) || isNilNode(b) {
		return isNilNode(a) && isNilNode(b)
	}
	av, bv := reflect.ValueOf(a), reflect.ValueOf(b)
	if av.Type() != bv.Type() {
		return false
	}
	if av.Kind() == reflect.Pointer {
		return av.Pointer() == bv.Pointer()
	}
	if av.Type().Comparable() {
		return av.Interface() == bv.Interface()
	}
	return false
}

// ReplaceAssertion mirrors Node.replace with the actual
// source Map[Parameter.In,Expr], not a Go pointer-keyed map or rendered
// Type key. The source type-test/contains guard runs in isDefinedAt
// and again in apply before the selected Map.apply.
func ReplaceAssertion(a Assertion,substitutions SourceParameterInSubstitutions)Assertion{
    if !substitutions.Valid(){panic("source Parameter.In substitution map unavailable")}
    if a==nil||substitutions.Len()==0{return a}
    n:=Transform(a,func(n Node)bool{
        parameter,ok:=n.(*ParameterIn)
        if !ok{return false}
        present,known:=substitutions.Contains(parameter)
        if !known{panic("source Parameter.In substitution guard unavailable")}
        return present
    },func(n Node)Node{
        parameter:=n.(*ParameterIn)
        replacement,matched,known:=ScopedSourceParameterInReplacement(substitutions,parameter)
        if !known||!matched{panic("source Parameter.In substitution application unavailable")}
        return replacement
    })
    assertion,ok:=n.(Assertion)
    if !ok{panic("ReplaceAssertion: transformed root is not an assertion")}
    return assertion
}
