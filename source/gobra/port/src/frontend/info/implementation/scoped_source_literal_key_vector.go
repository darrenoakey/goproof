/*
 * Scala (https://www.scala-lang.org)
 * Copyright EPFL and Lightbend, Inc. dba Akka
 * Licensed under Apache License 2.0
 * (http://www.apache.org/licenses/LICENSE-2.0).
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */
// Modified 2027-01-01: selected actual Vector map/filter outer reference
// law for Gobra Assignability.scala areAllConstantKeysDifferent.
// Copyright (c) 2011-2020 ETH Zurich (Gobra original caller).
// Scala 2.13.18 Vector.scala; licenses/NOTICE in viper/port/licenses.
// No arbitrary input constructor exposed, no generic backing-tree parity.
package implementation

import ast "gobra-direct/ast/frontend"

type sourceLiteralKeyCell[A any]struct{values []A}
type sourceLiteralKeyVector[A any]struct{
    identity any
    cell *sourceLiteralKeyCell[A]
}
// Actual selected map completes into fresh owns-positive values;
// empty is the canonical source Vector0. Private caller only.
func newSourceLiteralKeyVector[A any](values []A)sourceLiteralKeyVector[A]{
    if len(values)==0{return sourceLiteralKeyVector[A]{identity:ast.SourceCanonicalVector0Reference()}}
    cell:=&sourceLiteralKeyCell[A]{values:values}
    return sourceLiteralKeyVector[A]{identity:cell,cell:cell}
}
func(v sourceLiteralKeyVector[A])values()[]A{
    if v.cell==nil{
        if v.identity!=ast.SourceCanonicalVector0Reference(){panic(scopedReceiverCollectionUnavailable{stage:"actual literal key Vector0"})}
        return nil
    }
    if v.identity!=v.cell||len(v.cell.values)==0{panic(scopedReceiverCollectionUnavailable{stage:"actual literal key Vector owner"})}
    return v.cell.values
}
// For selected Vector.filter, Vector1 returns this iff every callback
// accepts; BigVector always completes its separate VectorBuilder result.
// All callbacks occur in source order; no backing array identity claimed.
func sourceLiteralKeyFilter[A any](v sourceLiteralKeyVector[A],keep func(A)bool)sourceLiteralKeyVector[A]{
    values:=v.values()
    var kept []A
    for _,value:=range values{if keep(value){kept=append(kept,value)}}
    if len(values)<=32&&len(kept)==len(values){return v}
    return newSourceLiteralKeyVector(kept)
}
