// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon Config.scala 7d9c58fb final verify(),
// Silver SilFrontEndConfig.scala 8caa794d onError and Scallop4.0.4
// Exceptions.scala a0fa3b60. Exact actual retained source owners;
// unbound physical effects/other exception branches remain unqualified.
package silicon

import (
    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

// Version pattern matches actual case-object identity. The original
// module access itself occurs in the first case even for another type.
func(w *sourceDirectScallopExceptionWitness) sourceMatchVersion(e sourceDirectScallopThrowable)(bool,bool) {
    module,known:=w.sourceVersion()
    if !known { return false,false }
    expected,known:=module.(*sourceDirectScallopVersion)
    if !known || expected==nil { return false,false }
    actual,isVersion:=e.(*sourceDirectScallopVersion)
    return isVersion && actual==expected,true
}
func sourceMatchScallopHelp(e sourceDirectScallopThrowable)(bool,bool) {
    help,isHelp:=e.(*sourceDirectScallopHelp)
    if !isHelp { return false,true }
    if help==nil || !help.inherited.known() { return false,false }
    return true,true
}

// Original ScallopException.unapply returns Some(e.message) after the
// nominal superclass match. The actual companion module access is a
// required source witness, not substituted with Throwable.getMessage.
func sourceMatchScallopException(e sourceDirectScallopThrowable,module func()bool)(sourceoption.Option[string],bool) {
    var base *sourceDirectScallopException
    switch v:=e.(type) {
    case *sourceDirectScallopWrongOptionFormat:
        if v==nil { return sourceoption.Option[string]{},false }; base=&v.sourceDirectScallopException
    case *sourceDirectScallopRequiredOptionNotFound:
        if v==nil { return sourceoption.Option[string]{},false }; base=&v.sourceDirectScallopException
    case *sourceDirectScallopValidationFailure:
        if v==nil { return sourceoption.Option[string]{},false }; base=&v.sourceDirectScallopException
    default:
        return sourceoption.None[string](),true
    }
    if !base.inherited.known() || module==nil || !module() { return sourceoption.Option[string]{},false }
    return sourceoption.Some(base.message),true
}

type sourceDirectSiliconConfigVerifyEffects struct {
    exceptions *sourceDirectScallopExceptionWitness
    reflection func()(*scallop.SourceScallopReflectionWitness,bool)
    scallopExceptionModule func()bool
    formatHelp func(*scallop.SourceScallopHelpFormatter,*scallop.SourceScallopHelpBuilder,string)(string,bool)
    println func(string)bool
}

// Final original verify() on the actual retained root. The known
// exception from verifyBuilder's catch goes to the original subclass
// onError. No successful result is invented for an unknown source effect.
func(o *sourceDirectSiliconConfigOwner) sourceVerify(w sourceDirectSiliconConfigVerifyEffects)(sourceoption.Option[sourceDirectScallopThrowable],bool) {
    unknown:=sourceoption.Option[sourceDirectScallopThrowable]{}
    if o==nil || o.self!=o || o.base==nil || o.final==nil || o.validations==nil { return unknown,false }
    root,known:=o.base.ScopedSiliconSourceRoot()
    if !known || root!=o.validations.root { return unknown,false }
    constructors,known:=w.exceptions.sourceVerifyConstructors()
    if !known { return unknown,false }
    thrown,known:=scallop.SourceScallopRootVerifyTyped(root,w.reflection,constructors)
    if !known || !thrown.Known() { return unknown,false }
    if thrown.IsEmpty() { return thrown,true }
    e:=thrown.Get()
    return silver.ScopedSourceSiliconConfigOnError(o.base,e,
        silver.ScopedSourceSiliconConfigErrorEffects[sourceDirectScallopThrowable]{
            MatchVersion:w.exceptions.sourceMatchVersion,
            MatchHelp:sourceMatchScallopHelp,
            MatchScallopException:func(e sourceDirectScallopThrowable)(sourceoption.Option[string],bool){
                return sourceMatchScallopException(e,w.scallopExceptionModule)
            },
            FormatHelp:w.formatHelp,Println:w.println,
        })
}

// Original subclass constructor completes only after its final verify()
// has returned. A known propagated throwable prevents owner completion.
// Actual selected native Config fields/ABI and unqualified effects remain
// outside this source-only constructor route.
func newSourceDirectSiliconConfig[F,P,U,R,L any](
    args sourcewriterlist.List[string],
    effects scallop.SourceScallopConcreteEffects,
    module func()(*scallop.SourceScallopPackageConverters[F,P,U,R],bool),
    convertCounterexample func(string)(silver.CounterexampleModel,bool),
    fileEffects silver.ScopedSourceConfigFileEffects[F],
    locale *sourceDirectDefaultLocaleOwner[L],
    z3,cvc5 *sourceStdIOProverModuleWitness,
    mapCompanion func()bool,
    join,state *sourceDirectConfigEnumWitness,
    runtime *sourceDirectConfigRuntimeWitness,
    siliconModule *sourceDirectSiliconModuleWitness,
    executorModule func()bool,
    api *sourceDirectZ3APIModuleWitness,
    verifyEffects sourceDirectSiliconConfigVerifyEffects,
) (*sourceDirectSiliconConfigOwner,sourceoption.Option[sourceDirectScallopThrowable],bool) {
    owner,known:=newSourceDirectSiliconConfigOwner(args,effects,module,convertCounterexample,fileEffects,locale,z3,cvc5,mapCompanion,join,state,runtime,siliconModule,executorModule,api)
    if !known { return nil,sourceoption.Option[sourceDirectScallopThrowable]{},false }
    thrown,known:=owner.sourceVerify(verifyEffects)
    if !known || thrown.IsDefined() { return nil,thrown,known }
    owner.complete=true
    return owner,thrown,true
}
