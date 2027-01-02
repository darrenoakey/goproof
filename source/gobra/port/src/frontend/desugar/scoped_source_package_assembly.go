// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala442–459 package Program assembly. Scala 2.13.18
// List.appendedAll, StrictOptimized concat and Vector.appendedAll:
// Apache License 2.0; original dependency notice/publication hold retained.
// This selected outer-occurrence law does not model radix backing or
// arbitrary IterableOnce provenance.
package desugar
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
)
// Actual immutable List ++ Vector uses strict List builder (not :::),
// including empty Vector suffix. Fresh nonempty list; canonical Nil
// if both inputs empty. Callback-free selected original builder order.
func sourcePackageAdditionalConcat(left *sourceAdditionalMemberList,right in.SourceDesugarResultVector[in.Member])*sourceAdditionalMemberList{
    var first,last *sourceAdditionalMemberList
    add:=func(m in.Member){
        c:=&sourceAdditionalMemberList{head:m}
        if first==nil{first=c}else{last.tail=c};last=c
    }
    for c:=left;c!=nil;c=c.tail{add(c.head)}
    for i:=0;i<right.Len();i++{add(right.At(i))}
    return first
}
// Actual Vector ++ immutable List: canonical Nil has knownSize 0,
// retaining the exact left Vector. Positive immutable List has unknown
// size; original strict Vector builder creates fresh positive outer
// Vector, including empty left. Physical builder backing stays held.
func sourcePackageMemberConcat(left in.SourceDesugarResultVector[in.Member],right *sourceAdditionalMemberList)in.SourceDesugarResultVector[in.Member]{
    if right==nil{return left}
    values:=left.Values()
    for c:=right;c!=nil;c=c.tail{values=append(values,c.head)}
    return in.NewSourceDesugarResultVectorFromMappedResult(values)
}
func(d *desugarer)sourcePackageProgram(p *ast.PPackage,members in.SourceDesugarResultVector[in.Member])*in.Program{
    finalized:=d.sourceFinalizedMembers()
    missing:=d.sourceMissingImplProofs()
    additional:=sourcePackageAdditionalConcat(finalized,missing)
    // First actual concat for computeMemberProxies; existing lookup table
    // consumer projects the values, no source vector inference there.
    table:=d.scopedLocalLookupTableDemand(func()[]in.Member{
        lookupMembers:=sourcePackageMemberConcat(members,additional)
        return lookupMembers.Values()
    })
    // Original final argument order: types.toVector, independent second
    // dMembers++additionalMembers, table, then metadata.
    types:=d.sourceScopedTypesVector()
    resultMembers:=sourcePackageMemberConcat(members,additional)
    return in.NewSourceProgram(in.SourceProgramFields{Types:types,Members:resultMembers},table,d.meta(p,d.info))
}
