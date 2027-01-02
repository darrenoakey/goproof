// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/unknowns/UnknownValuesImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Dependencies:
//   - gobra-direct/translator/names: UnknownValuesDomain (Scala translator.Names.unknownValuesDomain).
//   - gobra-direct/viper/silver (flat): NewDomain, NewDomainFunc, DomainFuncAppObj.Apply (Scala
//     DomainFuncApp(func, args, map)).
//   - gobra-direct/viper/rt: Map, EmptyMap, None.
package unknowns

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"fmt"

	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// UnknownValuesImpl mirrors class UnknownValuesImpl extends UnknownValues.
type UnknownValuesImpl struct {
	// genFunctions is kept newest first, matching Scala's `genFunctions ::= newFunc` prepend.
	genFunctions sourcewriterlist.List[*vpr.DomainFunc]
    sourceDomain bool
	counter      int32
}

// NewUnknownValuesImpl constructs an UnknownValuesImpl with no generated functions.
func NewUnknownValuesImpl() *UnknownValuesImpl {
	return &UnknownValuesImpl{genFunctions:sourcewriterlist.Nil[*vpr.DomainFunc]()}
}

func NewScopedSourceUnknownValuesImpl()*UnknownValuesImpl{return &UnknownValuesImpl{genFunctions:sourcewriterlist.Nil[*vpr.DomainFunc](),sourceDomain:true}}

// Finalize emits the unknown-values domain when at least one unknown value was generated.
func (u *UnknownValuesImpl) Finalize(addMemberFn func(vpr.Member)) {
    if !u.genFunctions.Known(){if u.sourceDomain{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual unknown functions List"})};return}
    if !u.genFunctions.IsEmpty(){
        if u.sourceDomain{
            // Original named arguments typVars Nil before functions
            // retained actual List and axioms Nil.
            tv:=sourcewriterlist.Nil[*vpr.TypeVar]()
            fs:=u.genFunctions
            axs:=sourcewriterlist.Nil[vpr.DomainAxiom]()
            d,known:=vpr.NewScopedSourceListDomain(names.UnknownValuesDomain,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
            if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual unknown values Domain"})}
            addMemberFn(d)
        }else{
            addMemberFn(vpr.NewDomain(names.UnknownValuesDomain,u.genFunctions.Values(),[]vpr.DomainAxiom{},[]*vpr.TypeVar{},rt.None[rt.Map[string,string]](),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos))
        }
    }
}

// UnknownValue returns a fresh nullary domain function application of type t.
func (u *UnknownValuesImpl) UnknownValue(t vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	function := u.genFunction(t)
	return vpr.DomainFuncAppObj.Apply(function, []vpr.Exp{}, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// genFunction declares the next fresh domain function `<domain>_<counter>` of type t.
func (u *UnknownValuesImpl) genFunction(t vpr.Type) *vpr.DomainFunc {
    var newFunc *vpr.DomainFunc
    if u.sourceDomain{
        var known bool
        newFunc,known=vpr.NewScopedSourceDefaultDomainFunc(u.funcName(),t,vpr.NoPosition,vpr.NoInfo,names.UnknownValuesDomain,vpr.NoTrafos)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual unknown value DomainFunc"})}
    }else{
        newFunc=vpr.NewDomainFunc(u.funcName(),[]vpr.AnyLocalVarDecl{},t,false,rt.None[string](),vpr.NoPosition,vpr.NoInfo,names.UnknownValuesDomain,vpr.NoTrafos)
    }
    if !u.genFunctions.Known(){if u.sourceDomain{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual unknown values List"})};u.genFunctions=sourcewriterlist.Nil[*vpr.DomainFunc]()}
    u.genFunctions=sourcewriterlist.Cons(newFunc,u.genFunctions)
	u.counter++
	return newFunc
}

// funcName is the Scala `s"${domainName}_$counter"` at the current counter value.
func (u *UnknownValuesImpl) funcName() string {
	return fmt.Sprintf("%s_%d", names.UnknownValuesDomain, u.counter)
}
