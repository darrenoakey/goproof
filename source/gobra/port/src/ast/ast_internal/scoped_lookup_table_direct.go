// Pinned Gobra Program.scala:33–76 actual immutable LookupTable fields
// and direct lookup/values methods. The transitive lazy source, Map.++
// merge and actual downstream typed transformations remain separate.
package internal

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
    "unicode/utf8"
)

// Actual same immutable map carriers as frontend registrations; these
// aliases do not widen/re-key/copy any source map or proxy reference.
type SourceMethodMap = scalachamp.Map[*MethodProxy,MethodLikeMember]
type SourceFunctionMap = scalachamp.Map[*FunctionProxy,FunctionLikeMember]
type SourceMPredicateMap = scalachamp.Map[*MPredicateProxy,MPredicateLikeMember]
type SourceFPredicateMap = scalachamp.Map[*FPredicateProxy,FPredicateLikeMember]
type SourceFunctionLitMap = scalachamp.Map[*FunctionLitProxy,FunctionLitLike]
type SourceProofAliasMap = scalachamp.Map[*ScopedSourceProofAliasKey,*FPredicateProxy]

// The nine exact source constructor vals in source order. Each map is a
// persistent immutable snapshot; a later Desugarer registration cannot
// mutate the earlier captured value.
type ScopedSourceLookupTableFields struct{
    DefinedTypes SourceDefinedTypeMap
    Methods SourceMethodMap
    Functions SourceFunctionMap
    MPredicates SourceMPredicateMap
    FPredicates SourceFPredicateMap
    FuncLiterals SourceFunctionLitMap
    MemberProxies SourceMemberProxiesMap
    InterfaceImplementations SourceInterfaceImplementationsMap
    ProofAliases SourceProofAliasMap
}
func (f ScopedSourceLookupTableFields) valid()bool{
    return f.DefinedTypes.Valid()&&f.Methods.Valid()&&f.Functions.Valid()&&
        f.MPredicates.Valid()&&f.FPredicates.Valid()&&f.FuncLiterals.Valid()&&
        f.MemberProxies.Valid()&&f.InterfaceImplementations.Valid()&&f.ProofAliases.Valid()
}

type ScopedLookupTableUnavailable struct{ Stage string }
func (e ScopedLookupTableUnavailable) Error()string{return "scoped source LookupTable unavailable: "+e.Stage}

// Source constructor. No ordinary native-map shadow is allocated, so
// unconverted paths must refuse rather than silently see empty tables.
func NewScopedSourceLookupTable(fields ScopedSourceLookupTableFields)*LookupTable{
    if !fields.valid(){panic(ScopedLookupTableUnavailable{Stage:"source constructor maps"})}
    return &LookupTable{scopedSource:&fields,scopedTransitive:&scopedLookupTransitiveCache{}}
}

// Actual immutable source constructor projection for internal source
// transformations. It does not expose mutable maps or rebuild references.
// The ordinary table is not evidence for a source table.
func (l *LookupTable) ScopedSourceFields()(ScopedSourceLookupTableFields,bool){
    if l==nil||l.scopedSource==nil{return ScopedSourceLookupTableFields{},false}
    return *l.scopedSource,true
}
// SameScopedSourceOwner compares the actual constructor-owned immutable
// source fields and lazy pair owner across the existing Context table
// value copies. No structural package or rendered-key substitute.
func (l *LookupTable) SameScopedSourceOwner(other *LookupTable)bool{
    return l!=nil&&other!=nil&&l.scopedSource!=nil&&l.scopedTransitive!=nil&&
        l.scopedSource==other.scopedSource&&l.scopedTransitive==other.scopedTransitive
}
func (l *LookupTable) rejectScopedRaw(stage string){
    if l!=nil&&l.scopedSource!=nil{panic(ScopedLookupTableUnavailable{Stage:stage})}
}

func (l *LookupTable) scopedLookupDefinedType(t *DefinedT)Type{
    if t==nil{panic(ScopedLookupTableUnavailable{Stage:"defined type lookup operand"})}
    key:=&SourceDefinedTypeKey{Name:t.Name,Addressability:t.GetAddressability()}
    value,found,known:=l.scopedSource.DefinedTypes.Get(key)
    if !known{panic(ScopedLookupTableUnavailable{Stage:"definedTypes.apply"})}
    if !found{
        // Map0 can establish absence without demanding key hash or
        // equality. The subsequent source diagnostic still requires
        // a faithfully decoded String.
        if !utf8.ValidString(t.Name){panic(ScopedLookupTableUnavailable{Stage:"definedTypes.apply missing diagnostic name"})}
        panic(rt.NewNoSuchElementException("key not found: ("+t.Name+","+t.GetAddressability().String()+")"))
    }
    return value
}

// Actual source Map.apply on the actual proxy product. A missing known
// key's original error message forces lazy source proxy formatting, whose
// complete position/format domain is not yet translated. Refuse that
// diagnostic path technically, never substitute nil or fabricated text.
func scopedLookupProxyApply[K Proxy,V any](m scalachamp.Map[K,V],key K)V{
    value,found,known:=m.Get(key)
    if !known{panic(ScopedLookupTableUnavailable{Stage:"proxy Map.apply"})}
    if !found{panic(ScopedLookupTableUnavailable{Stage:"missing proxy Map.apply source diagnostic"})}
    return value
}

// Source Map.values projection in retained actual iterator order. The
// native ABI receives the values without replacing key representatives
// or sorting; the persistent map itself remains untouched.
func scopedLookupValues[K,V any](m scalachamp.Map[K,V])[]V{
    values:=make([]V,0,m.Len())
    if !m.Each(func(entry scalachamp.MapEntry[K,V])bool{
        values=append(values,entry.Value);return true
    }){panic(ScopedLookupTableUnavailable{Stage:"source Map.values"})}
    return values
}
