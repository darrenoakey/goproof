// Pinned Gobra's actual immutable LookupTable Map domains. Canonical
// pure law identities shared by producers, transforms and Map.concat.
// No map entries, source owner, cache, generation or mutable collection
// is retained here; only exact closed hash/equality/reference callbacks.
package internal

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
)

func scopedMemberProxyMapOps[K Proxy, V any](same func(V, V) (bool, bool)) (*scalachamp.MapOps[K, V], bool) {
	keys, known := scalachamp.NewOps(
		func(k K) (uint32, bool) { return ScopedSourceInternalProxyHash(k) },
		func(a, b K) (bool, bool) { return ScopedSourceInternalProxyEqual(a, b) },
		func(a, b K) (bool, bool) { return ScopedSourceInternalProxySame(a, b) })
	if !known {
		return nil, false
	}
	return scalachamp.NewMapOps(keys, same)
}

func scopedMethodMemberAdmitted(v MethodLikeMember) bool {
	switch x := v.(type) {
	case *Method:
		return x != nil
	case *PureMethod:
		return x != nil
	case *BuiltInMethod:
		return x != nil
	}
	return false
}
func scopedMethodMemberSame(a, b MethodLikeMember) (bool, bool) {
	if !scopedMethodMemberAdmitted(a) || !scopedMethodMemberAdmitted(b) {
		return false, false
	}
	return a == b, true
}
func scopedFunctionMemberAdmitted(v FunctionLikeMember) bool {
	switch x := v.(type) {
	case *Function:
		return x != nil
	case *PureFunction:
		return x != nil
	case *BuiltInFunction:
		return x != nil
	}
	return false
}
func scopedFunctionMemberSame(a, b FunctionLikeMember) (bool, bool) {
	if !scopedFunctionMemberAdmitted(a) || !scopedFunctionMemberAdmitted(b) {
		return false, false
	}
	return a == b, true
}
func scopedMPredicateMemberAdmitted(v MPredicateLikeMember) bool {
	switch x := v.(type) {
	case *MPredicate:
		return x != nil
	case *BuiltInMPredicate:
		return x != nil
	}
	return false
}
func scopedMPredicateMemberSame(a, b MPredicateLikeMember) (bool, bool) {
	if !scopedMPredicateMemberAdmitted(a) || !scopedMPredicateMemberAdmitted(b) {
		return false, false
	}
	return a == b, true
}
func scopedFPredicateMemberAdmitted(v FPredicateLikeMember) bool {
	switch x := v.(type) {
	case *FPredicate:
		return x != nil
	case *BuiltInFPredicate:
		return x != nil
	}
	return false
}
func scopedFPredicateMemberSame(a, b FPredicateLikeMember) (bool, bool) {
	if !scopedFPredicateMemberAdmitted(a) || !scopedFPredicateMemberAdmitted(b) {
		return false, false
	}
	return a == b, true
}
func SourceFunctionLitAdmitted(v FunctionLitLike) bool {
	switch x := v.(type) {
	case *FunctionLit:
		return x != nil
	case *PureFunctionLit:
		return x != nil
	}
	return false
}
func scopedFunctionLitSame(a, b FunctionLitLike) (bool, bool) {
	if !SourceFunctionLitAdmitted(a) || !SourceFunctionLitAdmitted(b) {
		return false, false
	}
	return a == b, true
}

func scopedLocalProofAliasOps() (*scalachamp.MapOps[*ScopedSourceProofAliasKey, *FPredicateProxy], bool) {
	keys, known := scalachamp.NewOps(ScopedSourceProofAliasKeyHash, ScopedSourceProofAliasKeyEqual, ScopedSourceProofAliasKeySame)
	if !known {
		return nil, false
	}
	return scalachamp.NewMapOps(keys, func(a, b *FPredicateProxy) (bool, bool) { return ScopedSourceInternalProxySame(a, b) })
}

func scopedSourceInterfaceMapOps()(*scalachamp.MapOps[*InterfaceT,scalasorted.Set[Type]],bool){
    keys,ok:=scalachamp.NewOps(
        func(x *InterfaceT)(uint32,bool){return ScopedSourceInternalTypeHash(x)},
        func(a,b *InterfaceT)(bool,bool){return ScopedSourceInternalTypeEqual(a,b)},
        func(a,b *InterfaceT)(bool,bool){return ScopedSourceInternalTypeSame(a,b)})
    if !ok{return nil,false}
    return scalachamp.NewMapOps(keys,scalasorted.SameReference[Type])
}


func mustSourceOps[A any](ops *scalachamp.Ops[A],ok bool)*scalachamp.Ops[A]{
    if !ok{panic("invalid static source key operations")}
    return ops
}
func mustSourceMapOps[K,V any](ops *scalachamp.MapOps[K,V],ok bool)*scalachamp.MapOps[K,V]{
    if !ok{panic("invalid static source map operations")}
    return ops
}

var sourceDefinedTypeKeys=mustSourceOps(newSourceDefinedTypeKeyOps())
var sourceDefinedTypeMapLaw=mustSourceMapOps(scalachamp.NewMapOps(sourceDefinedTypeKeys,ScopedSourceInternalTypeSame))
var sourceMethodMapLaw=mustSourceMapOps(scopedMemberProxyMapOps[*MethodProxy](scopedMethodMemberSame))
var sourceFunctionMapLaw=mustSourceMapOps(scopedMemberProxyMapOps[*FunctionProxy](scopedFunctionMemberSame))
var sourceMPredicateMapLaw=mustSourceMapOps(scopedMemberProxyMapOps[*MPredicateProxy](scopedMPredicateMemberSame))
var sourceFPredicateMapLaw=mustSourceMapOps(scopedMemberProxyMapOps[*FPredicateProxy](scopedFPredicateMemberSame))
var sourceFunctionLitMapLaw=mustSourceMapOps(scopedMemberProxyMapOps[*FunctionLitProxy](scopedFunctionLitSame))
var sourceProofAliasMapLaw=mustSourceMapOps(scopedLocalProofAliasOps())
var sourceInterfaceImplementationsMapLaw=mustSourceMapOps(scopedSourceInterfaceMapOps())
var sourceMemberProxiesMapLaw=mustSourceMapOps(scalachamp.NewMapOps(
    mustSourceOps(scalachamp.NewOps(ScopedSourceInternalTypeHash,ScopedSourceInternalTypeEqual,ScopedSourceInternalTypeSame)),
    scalasorted.SameReference[MemberProxy]))

// The same immutable law object is returned to every actual producer
// of the corresponding source Map. Map.concat compares those pointers;
// no arbitrary callback equality, map rebuilding or hash recomputation.
func SourceDefinedTypeKeyOps()*scalachamp.Ops[*SourceDefinedTypeKey]{return sourceDefinedTypeKeys}
func SourceDefinedTypeMapOps()*scalachamp.MapOps[*SourceDefinedTypeKey,Type]{return sourceDefinedTypeMapLaw}
func SourceMethodMapOps()*scalachamp.MapOps[*MethodProxy,MethodLikeMember]{return sourceMethodMapLaw}
func SourceFunctionMapOps()*scalachamp.MapOps[*FunctionProxy,FunctionLikeMember]{return sourceFunctionMapLaw}
func SourceMPredicateMapOps()*scalachamp.MapOps[*MPredicateProxy,MPredicateLikeMember]{return sourceMPredicateMapLaw}
func SourceFPredicateMapOps()*scalachamp.MapOps[*FPredicateProxy,FPredicateLikeMember]{return sourceFPredicateMapLaw}
func SourceFunctionLitMapOps()*scalachamp.MapOps[*FunctionLitProxy,FunctionLitLike]{return sourceFunctionLitMapLaw}
func SourceProofAliasMapOps()*scalachamp.MapOps[*ScopedSourceProofAliasKey,*FPredicateProxy]{return sourceProofAliasMapLaw}
func SourceInterfaceImplementationsMapOps()*scalachamp.MapOps[*InterfaceT,scalasorted.Set[Type]]{return sourceInterfaceImplementationsMapLaw}
func SourceMemberProxiesMapOps()*scalachamp.MapOps[Type,scalasorted.Set[MemberProxy]]{return sourceMemberProxiesMapLaw}
