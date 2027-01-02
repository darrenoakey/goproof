// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Silver Statements.scala78–88, Statement.scala33,41,66
// and Visitor.scala visit: bounded actual writtenVars before distinct.
// While's actual recursive writtenVars/intersect/undeclLocalVars
// uses the separately retained Silver operand, not Gobra's copied utility.
package scalasilver

import (
    "gobra-direct/viper/deps/scalachamp"
    vpr "gobra-direct/viper/silver"
)

// Source visit applies the PF before any children, even when matched.
// Actual LocalVarAssign prepends whereas MethodCall appends targets.
// No generic legacy WrittenVars, no fake loop skip or bounding semantics.
func(d *SourceOutlineLocalVarCollections)sourceWrittenVisit(n vpr.Node,root vpr.Stmt,written *[]*vpr.LocalVar,
    active map[vpr.Node]bool,roots map[vpr.Stmt]bool)bool{
    if !sourceOutlineNodeAdmitted(n){return false}
    if active[n]{return false}
    active[n]=true
    defer delete(active,n)
    switch x:=n.(type){
    case *vpr.LocalVarAssign:
        // Source field is concrete LocalVar; native Lhs ABI is wider.
        lhs,ok:=x.Lhs().(*vpr.LocalVar)
        if !ok||!sourceOutlineNodeAdmitted(lhs){return false}
        *written=append([]*vpr.LocalVar{lhs},(*written)...)
    case *vpr.MethodCall:
        if vpr.ScopedSourceMethodCallVectorsMarked(x){
            _,targets,known:=vpr.ScopedSourceMethodCallVectors(x)
            if !known{return false}
            *written=append(append([]*vpr.LocalVar(nil),(*written)...),targets.Values()...)
        }else{
            *written=append(append([]*vpr.LocalVar(nil),(*written)...),x.Targets()...)
        }
    case *vpr.While:
        // Original closure captures s of THIS writtenVars invocation,
        // not the current While. Evaluate recursive writtenVars(body)
        // (including its own final strict distinct), then the enclosing
        // s.undeclLocalVars independent source traversal, then strict
        // List.intersect in full original occurrence-count order.
        body:=x.Body()
        nested,known:=d.sourceWrittenVars(body,roots)
        if !known{return false}
        undeclared,known:=d.sourceSilverUndeclLocalVars(root)
        if !known{return false}
        intersection,known:=scalachamp.IntersectStrictList(nested,undeclared,d.ops)
        if !known{return false}
        *written=append(append([]*vpr.LocalVar(nil),(*written)...),intersection...)
        // Actual Visitor.visit still visits ALL current While children
        // after the matched callback, including the body again.

    }
    children,handled,known:=vpr.ScopedSourceMethodSiteSubnodes(n)
    if handled{if !known{return false}}else{children=vpr.Nodes.Subnodes(n)}
    for _,child:=range children{
        if !d.sourceWrittenVisit(child,root,written,active,roots){return false}
    }
    return true
}

// Bounded actual writtenVars.distinct then OutlinesImpl .toSet.
// NewStmt is outside the prior bodyFree admitted traversal as well;
// no implicit no-op claim for its write.
func(d *SourceOutlineLocalVarCollections)Modified(body vpr.Stmt)(outlineFreeSet,bool){
    if d==nil||d.ops==nil{return outlineFreeSet{},false}
    unique,known:=d.sourceWrittenVars(body,make(map[vpr.Stmt]bool))
    if !known{return outlineFreeSet{},false}
    return d.ToSet(unique)
}

// Actual independent writtenVars invocation owns its List accumulator
// and original root. A finite source DAG can revisit shared children;
// only a recursive invocation/visitor active path is technical unknown.
func(d *SourceOutlineLocalVarCollections)sourceWrittenVars(root vpr.Stmt,roots map[vpr.Stmt]bool)([]*vpr.LocalVar,bool){
    if !sourceOutlineNodeAdmitted(root)||roots[root]{return nil,false}
    roots[root]=true
    defer delete(roots,root)
    var written []*vpr.LocalVar
    if !d.sourceWrittenVisit(root,root,&written,make(map[vpr.Node]bool),roots){return nil,false}
    return d.Distinct(written)
}
