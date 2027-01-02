// Pinned Gobra Desugar.scala:435–458, Program.scala:33–48.
// Actual local typed constructor argument order; global table remains
// unbound. The scoped request entry is not selected publicly.
package desugar

import in "gobra-direct/ast/ast_internal"

// Original local new LookupTable(definedTypes, definedMethods,
// definedFunctions, definedMPredicates, definedFPredicates,
// definedFuncLiterals, computeMemberProxies(dMembers++additionalMembers,
// interfaceImplementations, definedTypes), interfaceImplementations,
// implementationProofPredicateAliases).
//
// The first six immutable map values are captured BEFORE forcing the
// lazy interface map, whose typeD registrations may change current
// desugarer state. computeMemberProxies receives the later definedTypes
// value, and the constructor's eighth argument reuses the source lazy val.
func(d *desugarer)scopedLocalLookupTable(members []in.Member)*in.LookupTable{
    return d.scopedLocalLookupTableDemand(func()[]in.Member{return members})
}
func (d *desugarer) scopedLocalLookupTableDemand(memberDemand func()[]in.Member)*in.LookupTable{
    types:=d.requireScopedTypeRegistration()
    local:=d.scopedMembers
    local.require(d)
    defined:=types.definedTypes
    methods:=local.methods
    functions:=local.functions
    mpredicates:=local.mpredicates
    fpredicates:=local.fpredicates
    funcLiterals:=local.funcLiterals
    members:=memberDemand()

    implementations,ok:=d.scopedInterfaceImplementations()
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source local interfaceImplementations"})}
    memberProxies,ok:=scopedComputeMemberProxies(members,implementations,types.definedTypes)
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source local computeMemberProxies"})}
    implementations,ok=d.scopedInterfaceImplementations()
    if !ok{panic(scopedLoweringAttributionUnavailable{stage:"source local interfaceImplementations reuse"})}
    aliases:=local.aliases
    return in.NewScopedSourceLookupTable(in.ScopedSourceLookupTableFields{
        DefinedTypes:defined,Methods:methods,Functions:functions,
        MPredicates:mpredicates,FPredicates:fpredicates,FuncLiterals:funcLiterals,
        MemberProxies:memberProxies,InterfaceImplementations:implementations,
        ProofAliases:aliases,
    })
}
