// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected Config.scala f6a8ac73 7d9c58fb, JoinMode and
// StateConsolidationMode. Scala 2.13.18 Enumeration.scala bf61198f
// and mutable.HashMap.scala 86aa9541. Source-only closed actual
// modules; reflection/name/value-set and physical module lifecycle held.
package silicon

import (
    "fmt"
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/viper/deps/jdk21parseint"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)

type sourceDirectConfigEnumWitness struct {
    // Must be supplied by the actual selected module/class owner;
    // ordinary rt.Enumeration access alone does not certify it.
    Module func(kind string)(first,known bool)
    EnumerationClass func()bool
    ValClass func()bool
}
func(w *sourceDirectConfigEnumWitness) known() bool {
    return w!=nil && w.Module!=nil && w.EnumerationClass!=nil && w.ValClass!=nil
}

type sourceDirectConfigEnumValue struct {
    outer *sourceDirectConfigEnumOwner
    id int32
    name *string
    raw *rt.EnumValue
}
type sourceDirectConfigEnumOwner struct {
    self *sourceDirectConfigEnumOwner
    kind string
    witness *sourceDirectConfigEnumWitness
    vmap *scalachamp.SourceMutableLookupMap[int32,*sourceDirectConfigEnumValue]
    vset any
    vsetDefined bool
    nmap *scalachamp.SourceMutableLookupMap[int32,string]
    nextId int32
    nextName any
    topId,bottomId int32
    values []*sourceDirectConfigEnumValue
}

var sourceDirectConfigJoinEnum,sourceDirectConfigStateEnum *sourceDirectConfigEnumOwner

// Keep the existing concrete raw EnumValue representation used by
// the selected Config and annotation callers. Source enum ownership
// and lookup are retained separately, not inferred from these names.
func sourceDirectConfigEnumRaw(kind string) ([]*rt.EnumValue,bool) {
    switch kind {
    case "JoinMode":
        if JoinMode==nil { return nil,false }
        return []*rt.EnumValue{JoinMode.off,JoinMode.impure,JoinMode.all},true
    case "StateConsolidationMode":
        if StateConsolidationMode==nil { return nil,false }
        x:=StateConsolidationMode
        return []*rt.EnumValue{x.minimal,x.default_,x.retrying,x.minimalRetrying,
            x.moreCompleteExhale,x.lastRetry,x.retryingFailOnly,x.lastRetryFailOnly},true
    }
    return nil,false
}

func(m *sourceDirectConfigEnumOwner) known() bool {
    if m==nil || m.self!=m || !m.witness.known() ||
        m.vmap==nil || m.nmap==nil || m.vset!=nil ||
        m.vsetDefined || m.nextName!=nil || m.bottomId!=0 {
        return false
    }
    raw,known:=sourceDirectConfigEnumRaw(m.kind)
    if !known || len(raw)!=len(m.values) ||
        m.nextId!=int32(len(raw)) || m.topId!=m.nextId {
        return false
    }
    switch m.kind {
    case "JoinMode": if sourceDirectConfigJoinEnum!=m { return false }
    case "StateConsolidationMode": if sourceDirectConfigStateEnum!=m { return false }
    default: return false
    }
    for i,v:=range m.values {
        if v==nil || v.outer!=m || v.id!=int32(i) || v.name!=nil ||
            v.raw==nil || v.raw!=raw[i] || v.raw.Id()!=int(v.id) { return false }
    }
    return true
}

func sourceDirectConfigEnumAccess(kind string,w *sourceDirectConfigEnumWitness) (*sourceDirectConfigEnumOwner,bool) {
    if !w.known() { return nil,false }
    first,known:=w.Module(kind)
    if !known { return nil,false }
    var prior *sourceDirectConfigEnumOwner
    switch kind {
    case "JoinMode": prior=sourceDirectConfigJoinEnum
    case "StateConsolidationMode": prior=sourceDirectConfigStateEnum
    default: return nil,false
    }
    if !first { return prior,prior.known() && prior.witness==w }
    if prior!=nil || !w.EnumerationClass() { return nil,false }
    raw,known:=sourceDirectConfigEnumRaw(kind)
    if !known { return nil,false }
    keys,known:=scalachamp.NewOps(
        func(a int32)(uint32,bool){return uint32(a),true},
        func(a,b int32)(bool,bool){return a==b,true},
        func(a,b int32)(bool,bool){return a==b,true},
    )
    if !known { return nil,false }
    m:=&sourceDirectConfigEnumOwner{kind:kind,witness:w}
    m.self=m
    // Original Enumeration(0) field order, no initial value-set or
    // reflected names. Actual source maps retain their own owners.
    m.vmap,known=scalachamp.NewSourceMutableLookupMap[int32,*sourceDirectConfigEnumValue](keys)
    if !known { return nil,false }
    m.vset=nil
    m.vsetDefined=false
    m.nmap,known=scalachamp.NewSourceMutableLookupMap[int32,string](keys)
    if !known { return nil,false }
    m.nextId=0
    m.nextName=nil
    m.topId=0
    m.bottomId=0
    for _,representation:=range raw {
        // Original Value -> Value(nextId) -> Value(i,nextNameOrNull)
        // -> Val(i,name), with null name in these closed declarations.
        id:=m.nextId
        var name *string
        if !w.ValClass() || representation==nil || representation.Id()!=int(id) {
            return nil,false
        }
        value:=&sourceDirectConfigEnumValue{outer:m,id:id,name:name,raw:representation}
        present,known:=m.vmap.Contains(id)
        if !known || present { return nil,false }
        // Scala HashMap.update and addOne both call put0(getOld=false).
        if !m.vmap.AddOne(id,value) { return nil,false }
        m.vsetDefined=false
        m.nextId=id+1
        if m.nextId>m.topId { m.topId=m.nextId }
        if id<m.bottomId { m.bottomId=id }
        m.values=append(m.values,value)
    }
    switch kind {
    case "JoinMode": sourceDirectConfigJoinEnum=m
    case "StateConsolidationMode": sourceDirectConfigStateEnum=m
    }
    return m,m.known()
}

// Original Enumeration.apply(x:Int) is the actual vmap lookup. Unknown
// ids would throw NoSuchElementException, whose Scallop Try/error
// handler is not qualified by this selected successful-value path.
func(m *sourceDirectConfigEnumOwner) sourceApply(id int32) (*rt.EnumValue,bool) {
    if !m.known() { return nil,false }
    v,found,known:=m.vmap.Get(id)
    if !known || !found || v==nil || v.outer!=m || v.id!=id || v.raw==nil {
        return nil,false
    }
    return v.raw,true
}

func(m *sourceDirectConfigEnumOwner) sourceField(index int) (*rt.EnumValue,bool) {
    if !m.known() || index<0 || index>=len(m.values) { return nil,false }
    return m.values[index].raw,true
}

// Original helpText uses the closed named val ids, not reflective
// Enumeration names or enumeration values set construction.
func(m *sourceDirectConfigEnumOwner) sourceHelpText() (string,bool) {
    if !m.known() { return "",false }
    ids:=m.values
    switch m.kind {
    case "JoinMode":
        return fmt.Sprintf("  %d (off): No additional joins\n",ids[0].id)+
            fmt.Sprintf("  %d (impure): Immediately join all branch on impure conditionals\n",ids[1].id)+
            fmt.Sprintf("  %d (all): Join all branches when possible\n",ids[2].id),true
    case "StateConsolidationMode":
        return fmt.Sprintf("  %d (minimal): Minimal work, many incompletenesses\n",ids[0].id)+
            fmt.Sprintf("  %d (default): Most work, fewest incompletenesses\n",ids[1].id)+
            fmt.Sprintf("  %d (retrying): Similar to %d, but less eager (optional and failure-driven consolidation only on retry)\n",ids[2].id,ids[1].id)+
            fmt.Sprintf("  %d (minimalRetrying): Less eager and less complete than %d\n",ids[3].id,ids[1].id)+
            fmt.Sprintf("  %d (moreCompleteExhale): Intended for use with --moreCompleteExhale / --exhaleMode=1\n",ids[4].id)+
            fmt.Sprintf("  %d (lastRetry): Similar to %d, but only on last retry\n",ids[5].id,ids[2].id)+
            fmt.Sprintf("  %d (retryingFailOnly): Similar to %d, but performs no optional consolidation at all.\n",ids[6].id,ids[2].id)+
            fmt.Sprintf("  %d (lastRetryFailOnly): Similar to %d, but performs no optional consolidation at all.\n",ids[7].id,ids[5].id),true
    }
    return "",false
}

func sourceDirectConfigEnumConvert(kind string,w *sourceDirectConfigEnumWitness,text string) (*rt.EnumValue,bool) {
    // Original receiver module before mode.toInt argument.
    m,known:=sourceDirectConfigEnumAccess(kind,w)
    if !known || !utf8.ValidString(text) { return nil,false }
    id,valid:=jdk21parseint.Parse(utf16.Encode([]rune(text)))
    if !valid { return nil,false } // exception/Try source handler held
    return m.sourceApply(id)
}
