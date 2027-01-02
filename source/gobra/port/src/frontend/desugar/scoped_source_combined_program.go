// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala75–83 combine; Scala 2.13.18 Iterable/List/Vector
// source Apache License 2.0, notices held. Only the actual selected outer
// List and Vector occurrences, not radix backing or arbitrary sequences.
package desugar
import in "gobra-direct/ast/ast_internal"
type sourceCombinedList[A any]struct{head A;tail *sourceCombinedList[A]}
type sourceCombinedListBuilder[A any]struct{first,last *sourceCombinedList[A]}
func(b *sourceCombinedListBuilder[A])add(value A){
    c:=&sourceCombinedList[A]{head:value}
    if b.first==nil{b.first=c}else{b.last.tail=c};b.last=c
}
func sourceImportedMap[A any](list *sourceImportedPackageCell,f func(*desugaredPackage)A)*sourceCombinedList[A]{
    var b sourceCombinedListBuilder[A]
    for c:=list;c!=nil;c=c.tail{b.add(f(c.head))}
    return b.first
}
func sourceRequireProgramFields(p *in.Program)in.SourceProgramFields{
    f,known:=p.ScopedSourceProgramFields()
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"source combine internal Program owner"})}
    return f
}
func sourceImportedProgramFlatMap[A any](list *sourceCombinedList[*in.Program],f func(in.SourceProgramFields)in.SourceDesugarResultVector[A])*sourceCombinedList[A]{
    var b sourceCombinedListBuilder[A]
    for c:=list;c!=nil;c=c.tail{
        vector:=f(sourceRequireProgramFields(c.head))
        for i:=0;i<vector.Len();i++{b.add(vector.At(i))}
    }
    return b.first
}
// Actual Vector ++ generic positive immutable List: unknown knownSize
// invokes strict builder, fresh positive outer. Nil known-size zero
// returns left. This private selected helper never certifies a raw List.
func sourceCombinedVectorList[A any](left in.SourceDesugarResultVector[A],right *sourceCombinedList[A])in.SourceDesugarResultVector[A]{
    if right==nil{return left}
    values:=left.Values()
    for c:=right;c!=nil;c=c.tail{values=append(values,c.head)}
    return in.NewSourceDesugarResultVectorFromMappedResult(values)
}
// Actual selected known Vector ++ Vector; either empty retains the
// appropriate operand (including canonical Vec0). For both positive,
// original append/prepend loops, copy or VectorBuilder each produce
// fresh outer result. Physical backing and intermediate wide nodes held.
func sourceCombinedVectors[A any](left,right in.SourceDesugarResultVector[A])in.SourceDesugarResultVector[A]{
    if right.Len()==0{return left}
    if left.Len()==0{return right}
    return in.NewSourceDesugarResultVectorFromMappedResult(append(left.Values(),right.Values()...))
}
func sourceCombinePrograms(main *desugarer,program *in.Program,imported *sourceImportedPackageCell)*in.Program{
    ds:=sourceImportedMap(imported,func(p *desugaredPackage)*desugarer{return p.d})
    ps:=sourceImportedMap(imported,func(p *desugaredPackage)*in.Program{return p.program})
    mainTypes:=sourceRequireProgramFields(program).Types
    importedTypes:=sourceImportedProgramFlatMap(ps,func(f in.SourceProgramFields)in.SourceDesugarResultVector[in.TopType]{return f.Types})
    types:=sourceCombinedVectorList(mainTypes,importedTypes)
    mainMembers:=sourceRequireProgramFields(program).Members
    importedMembers:=sourceImportedProgramFlatMap(ps,func(f in.SourceProgramFields)in.SourceDesugarResultVector[in.Member]{return f.Members})
    members:=sourceCombinedVectorList(mainMembers,importedMembers)
    // Actual List.toSeq returns same List, then fresh prepended cons;
    // existing combineLookupTable callbacks take defensive ordered view.
    allDesugarers:=&sourceCombinedList[*desugarer]{head:main,tail:ds}
    var native []*desugarer
    for c:=allDesugarers;c!=nil;c=c.tail{native=append(native,c.head)}
    combined:=combineScopedLookupTableSource(native)
    builtIns:=in.NewSourceDesugarResultVectorFromMappedResult(sourceAdditionalMemberValues(combined.members))
    finalMembers:=sourceCombinedVectors(builtIns,members)
    return in.NewSourceProgram(in.SourceProgramFields{Types:types,Members:finalMembers},combined.table,program.Info)
}
