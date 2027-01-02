// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// GhostLessPrinter.scala68,171; GoifyingPrinter.scala231–232,254–255.
// Selected actual source zip/filter/map, not a combined native split.
package separation

import ast "gobra-direct/ast/frontend"

// Synchronous existing scoped report only; ordinary printer constructor
// and its native compatibility path stay unchanged.
func FormatScopedGhostLess(classifier GhostClassifier,pkg *ast.PPackage)string{
    if classifier==nil||pkg==nil{panic(sourceGhostVectorUnavailable{})}
    p:=NewGhostLessPrinter(classifier)
    p.scopedSourceTyping=true
    return p.Format(pkg)
}
type sourceGhostPrinterPair struct{expr ast.PExpression;ghost bool}
type sourceGhostPrinterPairVector struct{identity any;pairs []*sourceGhostPrinterPair}
type sourceGhostPrinterPairCell struct{_ byte}
func newSourceGhostPrinterPairs(pairs []*sourceGhostPrinterPair)sourceGhostPrinterPairVector{
    if len(pairs)==0{return sourceGhostPrinterPairVector{identity:ast.SourceCanonicalVector0Reference()}}
    return sourceGhostPrinterPairVector{identity:&sourceGhostPrinterPairCell{},pairs:pairs}
}
func sourceGhostPrinterSelect(exprs ast.SourceMeasureTupleVector,gt GhostType,ghost bool)ast.SourceMeasureTupleVector{
    // Original strict zip completes first, each actual source tuple2
    // retains the expression and the Boolean from the very same toTuple.
    flags:=ScopedSourceGhostTuple(gt)
    pairs:=make([]*sourceGhostPrinterPair,min(exprs.Len(),flags.Len()))
    for i:=range pairs{pairs[i]=&sourceGhostPrinterPair{expr:exprs.At(i),ghost:flags.At(i)}}
    zipped:=newSourceGhostPrinterPairs(pairs)
    // Scala Vector.filter retains Vector0/fully retained Vector1;
    // otherwise constructs a separate builder result. No predicate is
    // interleaved with the original zip or subsequent map.
    accepted:=make([]*sourceGhostPrinterPair,0,len(zipped.pairs))
    for _,p:=range zipped.pairs{if p.ghost==ghost{accepted=append(accepted,p)}}
    filtered:=zipped
    if len(zipped.pairs)>32||len(accepted)!=len(zipped.pairs){filtered=newSourceGhostPrinterPairs(accepted)}
    // Strict map(_._1) returns a new nonempty source AST Vector or the
    // shared empty. It never exposes the intermediate pair references.
    values:=make([]ast.PExpression,len(filtered.pairs))
    for i,p:=range filtered.pairs{values[i]=p.expr}
    return ast.NewSourceMeasureTupleVectorFromMapped(values)
}
