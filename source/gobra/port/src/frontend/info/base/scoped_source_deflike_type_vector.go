// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Actual declaration left.map(typ/idType) on retained source AST Vector.
package base
import ast "gobra-direct/ast/frontend"
func ScopedSourceMapDefLikeIdTypes(lefts ast.SourceDefLikeIDsVector,typ func(ast.PDefLikeId)Type)ScopedSourceFrontendTypeVector{
    if typ==nil{panic(sourceFrontendTypeVectorUnavailable{})}
    n:=lefts.Len()
    if n==0{return ScopedSourceTypeVector0()}
    values:=make([]Type,n)
    for i:=range values{values[i]=typ(lefts.At(i))}
    return ScopedSourceFrontendTypeVector{identity:&sourceFrontendTypeVectorCell{},values:values}
}
