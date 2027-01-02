// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// SymbolTable.scala70–101,204–222 and NameResolution.scala70–78,93.
// Actual selected source callable body vals, captured during the real
// constructor rather than synthesizing a new source Vector from Args().
package base

import ast "gobra-direct/ast/frontend"

type sourceCallableSignature struct {
    owner any
    decl any
    args ast.SourceParameterVector
    result *ast.PResult
    atomic bool
}
type sourceCallableSignatureUnavailable struct{}
func(sourceCallableSignatureUnavailable)Error()string{return "unresolved source callable signature"}

func(w *sourceCallableSignature)bound(owner,decl any)*sourceCallableSignature{
    // Only concrete source callable and ghost symbol pointers plus
    // concrete declaration pointers enter this private method.
    if w==nil || w.owner!=owner || w.decl!=decl{panic(sourceCallableSignatureUnavailable{})}
    return w
}

func NewScopedSourceFunction(decl *ast.PFunctionDecl,ghost bool,context ExternalTypeInfo)*Function{
    e:=NewFunction(decl,ghost,context)
    args:=decl.Args
    result:=decl.Result
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args,result:result}
    return e
}
func(e *Function)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
func NewScopedSourceClosure(lit *ast.PFunctionLit,ghost bool,context ExternalTypeInfo)*Closure{
    e:=NewClosure(lit,ghost,context) // already captures actual lit.args body val
    result:=lit.Decl.Result
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:lit,args:e.args,result:result}
    return e
}
func(e *Closure)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Lit).args
}
func NewScopedSourceMethodImpl(decl *ast.PMethodDecl,ghost bool,context ExternalTypeInfo)*MethodImpl{
    e:=NewMethodImpl(decl,ghost,context)
    args:=decl.Args
    result:=decl.Result
    atomic:=decl.Spec.IsAtomic
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args,result:result,atomic:atomic}
    return e
}
func(e *MethodImpl)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
func NewScopedSourceMethodSpec(spec *ast.PMethodSig,itfDef *ast.PInterfaceType,ghost bool,context ExternalTypeInfo)*MethodSpec{
    e:=NewMethodSpec(spec,itfDef,ghost,context)
    args:=spec.Args
    atomic:=spec.Spec.IsAtomic
    // MethodSpec.result is intentionally a def, not a captured val.
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:spec,args:args,atomic:atomic}
    return e
}
func(e *MethodSpec)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Spec).args
}

// Original SymbolTable.scala242–290 ghost callable body vals.
func NewScopedSourceFPredicate(decl *ast.PFPredicateDecl,context ExternalTypeInfo)*FPredicate{
    e:=NewFPredicate(decl,context)
    args:=decl.Args
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args}
    return e
}
func(e *FPredicate)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
func NewScopedSourceClosureSpec(decl *ast.PClosureSpecDecl,context ExternalTypeInfo)*ClosureSpec{
    e:=NewClosureSpec(decl,context)
    args:=decl.Args
    result:=decl.Result
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args,result:result}
    return e
}
func(e *ClosureSpec)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
func NewScopedSourceMPredicateImpl(decl *ast.PMPredicateDecl,context ExternalTypeInfo)*MPredicateImpl{
    e:=NewMPredicateImpl(decl,context)
    args:=decl.Args
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args}
    return e
}
func(e *MPredicateImpl)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
func NewScopedSourceMPredicateSpec(decl *ast.PMPredicateSig,itfDef *ast.PInterfaceType,context ExternalTypeInfo)*MPredicateSpec{
    e:=NewMPredicateSpec(decl,itfDef,context)
    args:=decl.Args
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args}
    return e
}
func(e *MPredicateSpec)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
func NewScopedSourceDomainFunction(decl *ast.PDomainFunction,domain *ast.PDomainType,context ExternalTypeInfo)*DomainFunction{
    e:=NewDomainFunction(decl,domain,context)
    args:=decl.Args
    result:=decl.Result
    e.sourceSignature=&sourceCallableSignature{owner:e,decl:decl,args:args,result:result}
    return e
}
func(e *DomainFunction)ScopedSourceArgsVector()ast.SourceParameterVector{
    if e==nil{panic(sourceCallableSignatureUnavailable{})}
    return e.sourceSignature.bound(e,e.Decl).args
}
