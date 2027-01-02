// Pinned Gobra Program.scala:79–89 actual LookupTable.merge.
// Exact original immutable Map.++ order, no rendered-key projection.
package internal

import "gobra-direct/viper/deps/scalachamp"

func scopedLookupMapConcat[K,V any](left,right scalachamp.Map[K,V])scalachamp.Map[K,V]{
    result,_,ok:=scalachamp.MapConcat(left,right)
    if !ok{panic(ScopedLookupTableUnavailable{Stage:"source LookupTable.merge Map.concat"})}
    return result
}

// Source always constructs a new LookupTable, even when some of its
// immutable Map.++ results reuse an existing source map. The successful
// transitive lazy cache of either old table is not copied into the new
// table. Each field uses the canonical exact typed source law pointer.
func (l *LookupTable) scopedSourceMerge(other *LookupTable)*LookupTable{
    left,selected:=l.ScopedSourceFields()
    if !selected{panic(ScopedLookupTableUnavailable{Stage:"source merge left table"})}
    right,selected:=other.ScopedSourceFields()
    if !selected{panic(ScopedLookupTableUnavailable{Stage:"source merge right table"})}
    return NewScopedSourceLookupTable(ScopedSourceLookupTableFields{
        DefinedTypes:scopedLookupMapConcat(left.DefinedTypes,right.DefinedTypes),
        Methods:scopedLookupMapConcat(left.Methods,right.Methods),
        Functions:scopedLookupMapConcat(left.Functions,right.Functions),
        MPredicates:scopedLookupMapConcat(left.MPredicates,right.MPredicates),
        FPredicates:scopedLookupMapConcat(left.FPredicates,right.FPredicates),
        FuncLiterals:scopedLookupMapConcat(left.FuncLiterals,right.FuncLiterals),
        MemberProxies:scopedLookupMapConcat(left.MemberProxies,right.MemberProxies),
        InterfaceImplementations:scopedLookupMapConcat(left.InterfaceImplementations,right.InterfaceImplementations),
        ProofAliases:scopedLookupMapConcat(left.ProofAliases,right.ProofAliases),
    })
}
