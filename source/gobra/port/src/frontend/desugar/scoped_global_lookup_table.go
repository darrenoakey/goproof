// Pinned Gobra Desugar.scala:91–143 actual combineLookupTable body.
// Uses the already retained typed source registration maps, four built-in
// category source producers and exact immutable Map.concat. This private
// scoped route is not selected by the ordinary public Desugar entry.
package desugar

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
)

// Actual desugarers.flatMap(_.definedTypes).toMap. Finish all source
// map traversal first, then the ordinary immutable Map factory builder.
func scopedCombineDefinedTypes(ds []*desugarer,a *scopedLoweringAttribution)(in.SourceDefinedTypeMap,bool){
    var zero in.SourceDefinedTypeMap
    if a==nil{return zero,false}
    var entries []scalachamp.MapEntry[*in.SourceDefinedTypeKey,in.Type]
    for _,d:=range ds{
        if d==nil||d.scopedAttribution!=a{return zero,false}
        r:=d.requireScopedTypeRegistration()
        if !r.definedTypes.Each(func(e scalachamp.MapEntry[*in.SourceDefinedTypeKey,in.Type])bool{
            entries=append(entries,e);return true
        }){return zero,false}
    }
    builder,ok:=scalachamp.NewMapBuilder(in.SourceDefinedTypeMapOps(),scalachamp.SmallMapFactory)
    if !ok||!builder.AddEntries(entries){return zero,false}
    return builder.Result(),true
}

// The original source global constructor always creates a new table.
// Its individual immutable map ++ operations admit the exact canonical
// typed law pointers; the source concat implementation retains actual
// key and value representatives and source reuse behavior.
func scopedGlobalMapConcat[K,V any](left,right scalachamp.Map[K,V])scalachamp.Map[K,V]{
    value,_,ok:=scalachamp.MapConcat(left,right)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source global Map.concat"})}
    return value
}

// Actual Map.values creates a distinct iterable view; iteration is
// demanded only by the original concat. These typed views never infer
// source maps or order from native slices.
type sourceBuiltinValuesView[K any,V in.Member]struct{m scalachamp.Map[K,V]}
func(v *sourceBuiltinValuesView[K,V])each(f func(in.Member)){
    if !v.m.Each(func(e scalachamp.MapEntry[K,V])bool{f(e.Value);return true}){
        panic(scopedLoweringAttributionUnavailable{stage:"source built-in Map.values"})
    }
}
func sourceBuiltinValues[K any,V in.Member](m scalachamp.Map[K,V])*sourceBuiltinValuesView[K,V]{return &sourceBuiltinValuesView[K,V]{m:m}}
type sourceCombinedTableResult struct{table *in.LookupTable;members *sourceAdditionalMemberList}
func combineScopedLookupTable(ds []*desugarer)(*in.LookupTable,[]in.Member){
    r:=combineScopedLookupTableSource(ds)
    return r.table,sourceAdditionalMemberValues(r.members)
}
func combineScopedLookupTableSource(ds []*desugarer)*sourceCombinedTableResult{
    fail:=func(stage string){panic(scopedLoweringAttributionUnavailable{stage:stage})}
    if len(ds)==0||ds[0]==nil||ds[0].scopedAttribution==nil{fail("source global desugarers")}
    a:=ds[0].scopedAttribution
    // Preserve actual main-then-imported desugarer sequence, never
    // reconstruct owners from native maps or infer an arbitrary context.
    local:=make([]*scopedLocalMemberMaps,len(ds))
    for i,d:=range ds{
        if d==nil||d.scopedAttribution!=a{fail("source global desugarer attribution")}
        local[i]=d.scopedMembers
    }

    // Original four category computations are separate and in order.
    builtInMethods,ok:=scopedCombinedBuiltinMethods(ds,a,in.SourceMethodMapOps())
    if !ok{fail("source combined built-in methods")}
    builtInFunctions,ok:=scopedCombinedBuiltinFunctions(ds,a,in.SourceFunctionMapOps())
    if !ok{fail("source combined built-in functions")}
    builtInMPredicates,ok:=scopedCombinedBuiltinMPredicates(ds,a,in.SourceMPredicateMapOps())
    if !ok{fail("source combined built-in method predicates")}
    builtInFPredicates,ok:=scopedCombinedBuiltinFPredicates(ds,a,in.SourceFPredicateMapOps())
    if !ok{fail("source combined built-in function predicates")}

    defined,ok:=scopedCombineDefinedTypes(ds,a)
    if !ok{fail("source combined defined types")}
    methods,ok:=scopedCombineLocalMemberField(local,a,func(m *scopedLocalMemberMaps)in.SourceMethodMap{return m.methods},in.SourceMethodMapOps())
    if !ok{fail("source combined methods")}
    mpredicates,ok:=scopedCombineLocalMemberField(local,a,func(m *scopedLocalMemberMaps)in.SourceMPredicateMap{return m.mpredicates},in.SourceMPredicateMapOps())
    if !ok{fail("source combined method predicates")}
    implementations,ok:=combineScopedInterfaceImplementations(ds)
    if !ok{fail("source combined interface implementations")}
    decls,ok:=scopedLocalMemberProxyDeclarations(methods,mpredicates)
    if !ok{fail("source combined member declaration iterable")}
    memberProxies,ok:=scopedComputeMemberProxies(decls,implementations,defined)
    if !ok{fail("source combined computeMemberProxies")}
    aliases,ok:=scopedCombineLocalMemberField(local,a,func(m *scopedLocalMemberMaps)in.SourceProofAliasMap{return m.aliases},in.SourceProofAliasMapOps())
    if !ok{fail("source combined proof aliases")}

    // Original constructor argument order is significant: methods ++
    // built-ins before the separate functions field traversal, then
    // mpredicates ++ before the separate fpredicates field traversal.
    allMethods:=scopedGlobalMapConcat(methods,builtInMethods)
    functions,ok:=scopedCombineLocalMemberField(local,a,func(m *scopedLocalMemberMaps)in.SourceFunctionMap{return m.functions},in.SourceFunctionMapOps())
    if !ok{fail("source combined functions")}
    allFunctions:=scopedGlobalMapConcat(functions,builtInFunctions)
    allMPredicates:=scopedGlobalMapConcat(mpredicates,builtInMPredicates)
    fpredicates,ok:=scopedCombineLocalMemberField(local,a,func(m *scopedLocalMemberMaps)in.SourceFPredicateMap{return m.fpredicates},in.SourceFPredicateMapOps())
    if !ok{fail("source combined function predicates")}
    allFPredicates:=scopedGlobalMapConcat(fpredicates,builtInFPredicates)
    literals,ok:=scopedCombineLocalMemberField(local,a,func(m *scopedLocalMemberMaps)in.SourceFunctionLitMap{return m.funcLiterals},in.SourceFunctionLitMapOps())
    if !ok{fail("source combined function literals")}
    table:=in.NewScopedSourceLookupTable(in.ScopedSourceLookupTableFields{
        DefinedTypes:defined,Methods:allMethods,Functions:allFunctions,
        MPredicates:allMPredicates,FPredicates:allFPredicates,FuncLiterals:literals,
        MemberProxies:memberProxies,InterfaceImplementations:implementations,ProofAliases:aliases,
    })

    // Original builtInMethods.values ++ functions.values ++ ... after
    // table construction. The source combine converts this to Vector
    // before appending ordinary members; the actual map order is retained.
    methodsView:=sourceBuiltinValues(builtInMethods)
    functionsView:=sourceBuiltinValues(builtInFunctions)
    builtIns:=sourceBuiltinFirstConcat(methodsView.each,functionsView.each)
    mPredicatesView:=sourceBuiltinValues(builtInMPredicates)
    builtIns=sourceBuiltinListConcat(builtIns,mPredicatesView.each)
    fPredicatesView:=sourceBuiltinValues(builtInFPredicates)
    builtIns=sourceBuiltinListConcat(builtIns,fPredicatesView.each)
    return &sourceCombinedTableResult{table:table,members:builtIns}
}
