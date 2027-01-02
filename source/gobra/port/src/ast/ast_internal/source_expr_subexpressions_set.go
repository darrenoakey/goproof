// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Program.scala:589–594. Actual recursive Expr Set producer.
package internal

import "gobra-direct/viper/deps/scalachamp"

type SourceExprSet = scalachamp.Set[Expr]

// One native domain for the actual source Expr structural hash/equality
// and occurrence reference (not pointer-derived hash). A native
// collection's Ops identity must be consistent across recursive batches.
var sourceInternalExprSetOps=func()*scalachamp.Ops[Expr]{
    ops,known:=scalachamp.NewOps(ScopedCGExprHash,ScopedCGExprEqual,ScopedCGExprSame)
    if !known{panic("source internal Expr Set key domain unavailable")}
    return ops
}()
func ScopedSourceExprSetOps()*scalachamp.Ops[Expr]{return sourceInternalExprSetOps}

// Actual source aux: subnodes.collect{ case e: Expr => e }.toSet.
// Complete the collection of qualifying direct subnodes before building
// the generic immutable Set; preserve source order and duplicates until
// the actual SetBuilder is responsible for eliminating them.
func scopedSourceDirectSubExpressions(x Expr)(SourceExprSet,bool){
    if isNilNode(x){return SourceExprSet{},false}
    subnodes:=Subnodes(x)
    var selected []Expr
    for _,n:=range subnodes{
        if e,ok:=n.(Expr);ok{selected=append(selected,e)}
    }
    b,known:=scalachamp.NewBuilder(sourceInternalExprSetOps,scalachamp.SetFactory)
    if !known||!b.AddValues(selected){return SourceExprSet{},false}
    return b.Result(),true
}

func ScopedSourceSubExpressions(x Expr)(SourceExprSet,bool){
    if isNilNode(x){return SourceExprSet{},false}
    sub,known:=scopedSourceDirectSubExpressions(x)
    if !known{return SourceExprSet{},false}
    // Source aux(x).flatMap(auxClosed) + x. Each recursive invocation
    // independently constructs its direct Set and flatMap. No visited
    // cache/postorder approximation; actual Set/HashSet factory and
    // batch AddSet laws preserve duplicates, representatives and order.
    closed,known:=scalachamp.FlatMap(sub,sourceInternalExprSetOps,func(child Expr)(scalachamp.Batch[Expr],bool){
        values,known:=ScopedSourceSubExpressions(child)
        if !known{return scalachamp.Batch[Expr]{},false}
        return scalachamp.FromSet(values),true
    })
    if !known{return SourceExprSet{},false}
    // The final + x is immutable incl, not Builder.addOne.
    return closed.Add(x)
}
