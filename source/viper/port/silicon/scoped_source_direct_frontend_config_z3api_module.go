// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 decider/Z3ProverAPI.scala
// 3231cf836723733a4859763cdbca8f8dcf8a8b5a, companion eager metadata.
// Actual source literal/boxed value owners and TreeSeqMap construction;
// no native Z3 context, parameters, invocation or solver interaction.
package silicon

import (
    "gobra-direct/viper/deps/scala21318treeseqmap"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

type sourceDirectZ3APIModuleWitness struct {
    Module func()(first,known bool)
    versionCompanion func()bool
    dependencyCompanion func()bool
    mapCompanion func()bool
    literalString func(string)(scala21318treeseqmap.SourceTreeSeqKey,bool)
    boxedBoolean func(bool)(any,bool)
    boxedInt func(int32)(any,bool)
    boxedDouble func(float64)(any,bool)
    // Actual positive varargs construction and retained empty-varargs
    // iterator at the original source module callsites.
    varargs func(int)bool
    emptyVarargs func()bool
    emptyIterator func()(bool,bool)
    equalValue func(any,any)(bool,bool)
}
func(w *sourceDirectZ3APIModuleWitness) known() bool {
    return w!=nil && w.Module!=nil && w.versionCompanion!=nil &&
        w.dependencyCompanion!=nil && w.mapCompanion!=nil &&
        w.literalString!=nil && w.boxedBoolean!=nil && w.boxedInt!=nil &&
        w.boxedDouble!=nil && w.varargs!=nil && w.emptyVarargs!=nil &&
        w.emptyIterator!=nil && w.equalValue!=nil
}

type sourceDirectZ3APIModuleOwner struct {
    self *sourceDirectZ3APIModuleOwner
    witness *sourceDirectZ3APIModuleWitness
    name string
    minVersion *Version
    maxVersion sourceoption.Option[*Version]
    environment string
    dependencies sourcewriterlist.List[*silver.DefaultDependency]
    staticPreamble string
    startUpArgs sourcewriterlist.List[string]
    randomizeSeedsSetting string
    randomizeSeedsOptions sourcewriterlist.List[string]
    // Original typed immutable Map[String,A] values share the erased
    // TreeSeqMap owner representation. String and boxed scalar values
    // retain their actual owners from the typed literal witnesses.
    initialOptions,boolParams,intParams,stringParams,doubleParams,allParams scala21318treeseqmap.SourceValueTreeSeqMap
}
var sourceDirectZ3APIModule *sourceDirectZ3APIModuleOwner

func(m *sourceDirectZ3APIModuleOwner) known() bool {
    if m==nil || m.self!=m || m!=sourceDirectZ3APIModule || !m.witness.known() ||
        m.name!="Z3-API" || !sourceVersionKnown(m.minVersion) ||
        !m.maxVersion.Known() || m.maxVersion.IsEmpty() ||
        !sourceVersionKnown(m.maxVersion.Get()) || m.environment!="Z3_EXE" ||
        !m.dependencies.Known() || !m.startUpArgs.Known() || !m.randomizeSeedsOptions.Known() {
        return false
    }
    values:=[]scala21318treeseqmap.SourceValueTreeSeqMap{
        m.initialOptions,m.boolParams,m.intParams,m.stringParams,m.doubleParams,m.allParams}
    sizes:=[]int{2,3,3,0,1,7}
    for i,value:=range values {
        size,known:=value.Size()
        if !known || size!=sizes[i] { return false }
    }
    return true
}

// One selected ArrowAssoc.-> key/value occurrence; the value is
// demanded only after the actual left String occurrence is retained.
type sourceDirectZ3APILiteralPair struct {
    key string
    value func()(any,bool)
}

func(w *sourceDirectZ3APIModuleWitness) sourceStringValue(text string) (any,bool) {
    s,known:=w.literalString(text)
    if !known || !scala21318treeseqmap.SourceTreeSeqKeyMatches(s,text) {
        return nil,false
    }
    return s,true
}

func(w *sourceDirectZ3APIModuleWitness) sourceMapLiteral(pairs ...sourceDirectZ3APILiteralPair) (scala21318treeseqmap.SourceValueTreeSeqMap,bool) {
    return scala21318treeseqmap.NewSourceValueTreeSeqLiteral(w.mapCompanion,
        func()(sourcewriterlist.List[*scala21318treeseqmap.SourceValueTreeSeqPair],bool){
            // Original receiver before ordered ArrowAssoc argument
            // occurrences, then actual varargs owner.
            values:=make([]*scala21318treeseqmap.SourceValueTreeSeqPair,0,len(pairs))
            for _,pair:=range pairs {
                key,known:=w.literalString(pair.key)
                if !known || !scala21318treeseqmap.SourceTreeSeqKeyMatches(key,pair.key) ||
                    pair.value==nil {
                    return sourcewriterlist.List[*scala21318treeseqmap.SourceValueTreeSeqPair]{},false
                }
                value,known:=pair.value()
                if !known || value==nil {
                    return sourcewriterlist.List[*scala21318treeseqmap.SourceValueTreeSeqPair]{},false
                }
                p,known:=scala21318treeseqmap.NewSourceValueTreeSeqPair(key,value)
                if !known {
                    return sourcewriterlist.List[*scala21318treeseqmap.SourceValueTreeSeqPair]{},false
                }
                values=append(values,p)
            }
            if !w.varargs(len(pairs)) {
                return sourcewriterlist.List[*scala21318treeseqmap.SourceValueTreeSeqPair]{},false
            }
            return sourcewriterlist.Literal(values...),true
        },w.equalValue)
}

// Original module initialization order, including all five static
// maps before allParams's three strict concat calls. No name-only
// pseudo-module or alternate native object can satisfy this witness.
func sourceDirectZ3APIModuleAccess(w *sourceDirectZ3APIModuleWitness) (*sourceDirectZ3APIModuleOwner,bool) {
    if !w.known() { return nil,false }
    first,known:=w.Module()
    if !known { return nil,false }
    if !first {
        prior:=sourceDirectZ3APIModule
        return prior,prior.known() && prior.witness==w
    }
    if sourceDirectZ3APIModule!=nil { return nil,false }
    m:=&sourceDirectZ3APIModuleOwner{witness:w}
    m.self=m
    m.name="Z3-API"
    if !w.versionCompanion() { return nil,false }
    m.minVersion,known=sourceNewVersion("4.16.0.0")
    if !known { return nil,false }
    if !w.versionCompanion() { return nil,false }
    max,known:=sourceNewVersion("4.16.0.0")
    if !known { return nil,false }
    m.maxVersion=sourceoption.Some(max)
    m.environment="Z3_EXE"
    if !w.dependencyCompanion() { return nil,false }
    dependency,known:=silver.ScopedSourceNewDefaultDependency("Z3",m.minVersion.Version(),"https://github.com/Z3Prover/z3")
    if !known { return nil,false }
    m.dependencies=sourcewriterlist.Literal(dependency)
    m.staticPreamble="/z3config.smt2"
    m.startUpArgs=sourcewriterlist.Literal("-smt2","-in")
    m.randomizeSeedsSetting="RANDOMIZE_SEEDS"
    m.randomizeSeedsOptions=sourcewriterlist.Literal("random_seed")

    m.initialOptions,known=w.sourceMapLiteral(
        sourceDirectZ3APILiteralPair{"auto_config",func()(any,bool){return w.sourceStringValue("false")}},
        sourceDirectZ3APILiteralPair{"type_check",func()(any,bool){return w.sourceStringValue("true")}},
    )
    if !known { return nil,false }
    m.boolParams,known=w.sourceMapLiteral(
        sourceDirectZ3APILiteralPair{"smt.delay_units",func()(any,bool){return w.boxedBoolean(true)}},
        sourceDirectZ3APILiteralPair{"smt.mbqi",func()(any,bool){return w.boxedBoolean(false)}},
        sourceDirectZ3APILiteralPair{"model.v2",func()(any,bool){return w.boxedBoolean(true)}},
    )
    if !known { return nil,false }
    m.intParams,known=w.sourceMapLiteral(
        sourceDirectZ3APILiteralPair{"smt.case_split",func()(any,bool){return w.boxedInt(3)}},
        sourceDirectZ3APILiteralPair{"smt.qi.max_multi_patterns",func()(any,bool){return w.boxedInt(1000)}},
        sourceDirectZ3APILiteralPair{"smt.arith.solver",func()(any,bool){return w.boxedInt(2)}},
    )
    if !known { return nil,false }
    m.stringParams,known=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(
        w.mapCompanion,w.emptyVarargs,w.emptyIterator)
    if !known { return nil,false }
    m.doubleParams,known=w.sourceMapLiteral(
        sourceDirectZ3APILiteralPair{"smt.qi.eager_threshold",func()(any,bool){return w.boxedDouble(100.0)}},
    )
    if !known { return nil,false }
    // Original boolParams ++ intParams ++ stringParams ++ doubleParams,
    // retaining erased source covariance and all actual boxed values.
    m.allParams,known=m.boolParams.ConcatMap(m.intParams,w.equalValue)
    if !known { return nil,false }
    m.allParams,known=m.allParams.ConcatMap(m.stringParams,w.equalValue)
    if !known { return nil,false }
    m.allParams,known=m.allParams.ConcatMap(m.doubleParams,w.equalValue)
    if !known { return nil,false }
    sourceDirectZ3APIModule=m
    return m,m.known()
}
