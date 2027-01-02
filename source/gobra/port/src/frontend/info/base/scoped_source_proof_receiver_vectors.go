// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// MemberTyping.scala actual memberProofs.map receiver then Vector.filter.
// Scala Vector.filterImpl selected outer result identity (official source),
// Scala 2.13.18 Vector.scala filterImpl, copyright EPFL and Lightbend, Inc.
// dba Akka; Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
// Modified 2027-01-01: selected outer filter result law; publication
// interoperability review required; no claim about backing arrays.
package base
import ast "gobra-direct/ast/frontend"
func ScopedSourceMapProofReceiverTypes(proofs ast.SourceMethodImplementationProofsVector,typ func(*ast.PMethodImplementationProof)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    n:=proofs.Len()
    if n==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,n)
    for i:=range values{values[i]=typ(proofs.At(i))}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
func(v ScopedSourceFrontendTypeVector)ScopedSourceFilterProofReceiverTypes(keep func(Type)bool)ScopedSourceFrontendTypeVector{
    if !v.known()||keep==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    if len(v.values)==0{return v}
    var values []Type
    for _,value:=range v.values{if keep(value){values=append(values,value)}}
    // Actual small Vector.filterImpl all passing preserves this;
    // BigVector always yields its separate builder result.
    if len(values)==len(v.values)&&len(values)<=32{return v}
    if len(values)==0{return ScopedSourceTypeVector0()}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
