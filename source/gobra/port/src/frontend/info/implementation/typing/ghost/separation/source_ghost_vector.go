// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// GhostType.scala14–29 and BuiltInMemberTyping.scala178–228,256.
// Selected original Vector.empty/literal/fill(true) source occurrences,
// retained by a fresh TupleGhostType. No generic slice provenance.
package separation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/viper/rt"
)

type sourceGhostVectorCell struct{ _ byte }
type sourceGhostVector struct {
    identity any
    values []bool
}
type sourceGhostTupleOwner struct {
    self *TupleGhostType
    vector sourceGhostVector
    length rt.Lazy[int]
    isGhost rt.Lazy[bool]
}
type sourceGhostVectorUnavailable struct{}
func(sourceGhostVectorUnavailable)Error()string{return "unresolved GhostType source Vector"}

func newSourceGhostVector(values []bool)sourceGhostVector{
    if len(values)==0{return sourceGhostVector{identity:ast.SourceCanonicalVector0Reference()}}
    if int64(len(values))>int64(1<<31-1){panic(sourceGhostVectorUnavailable{})}
    return sourceGhostVector{identity:&sourceGhostVectorCell{},values:cloneGhostTyping(values)}
}
func(v sourceGhostVector)bound()bool{
    if len(v.values)==0{return v.identity==ast.SourceCanonicalVector0Reference()}
    cell,ok:=v.identity.(*sourceGhostVectorCell)
    return ok && cell!=nil
}
func newSourceGhostTuple(v sourceGhostVector)*TupleGhostType{
    if !v.bound(){panic(sourceGhostVectorUnavailable{})}
    t:=NewTupleGhostType(v.values)
    t.source=&sourceGhostTupleOwner{self:t,vector:v}
    return t
}
func(t *TupleGhostType)sourceOwner()*sourceGhostTupleOwner{
    if t==nil || t.source==nil || t.source.self!=t || !t.source.vector.bound(){panic(sourceGhostVectorUnavailable{})}
    return t.source
}

// Original fixed builtin tag tuple literals. Each call constructs a
// new nonempty source Vector and a fresh TupleGhostType.
func ScopedSourceCloseGhostArguments()GhostType{return newSourceGhostTuple(newSourceGhostVector([]bool{false,true,true,true}))}
func ScopedSourceAppendGhostArguments()GhostType{return newSourceGhostTuple(newSourceGhostVector([]bool{true,false,false}))}
func ScopedSourceCopyGhostArguments()GhostType{return newSourceGhostTuple(newSourceGhostVector([]bool{false,false,true}))}
func ScopedSourceInvariantGhostArguments()GhostType{return newSourceGhostTuple(newSourceGhostVector([]bool{true}))}
func ScopedSourceNotGhost()GhostType{return newSourceGhostTuple(newSourceGhostVector(nil))}
func ScopedSourceIsGhost()GhostType{return newSourceGhostTuple(newSourceGhostVector([]bool{true}))}

func ScopedSourceGhostArgsFill(arity int)GhostType{
    if arity<0 {arity=0} // original Vector.fill(n) empty for n<=0
    if int64(arity)>int64(1<<31-1){panic(sourceGhostVectorUnavailable{})}
    values:=make([]bool,arity)
    for i:=range values{values[i]=true}
    return newSourceGhostTuple(newSourceGhostVector(values))
}

// GhostAssignability.scala194: actual tail.toTuple is the retained
// source vector; head +: tail constructs a fresh nonempty Vector.
// This is not a conversion of an arbitrary native ToTuple result.
func ScopedSourceGhostPrepend(head bool,tail GhostType)GhostType{
    t,ok:=tail.(*TupleGhostType)
    if !ok || t==nil || t.source==nil{panic(sourceGhostVectorUnavailable{})}
    v:=t.sourceOwner().vector
    if int64(len(v.values))>=int64(1<<31-1){panic(sourceGhostVectorUnavailable{})}
    values:=make([]bool,len(v.values)+1)
    values[0]=head
    copy(values[1:],v.values)
    return newSourceGhostTuple(newSourceGhostVector(values))
}

// Original strict parameters.map(p => predicate(p)), retaining the
// incoming source Vector and actual newly produced bool Vector result.
func ScopedSourceGhostMapParameters(params ast.SourceParameterVector,predicate func(ast.PParameter)bool)GhostType{
    if predicate==nil{panic(sourceGhostVectorUnavailable{})}
    if params.Len()==0{return newSourceGhostTuple(newSourceGhostVector(nil))}
    flags:=make([]bool,params.Len())
    for i,p:=range params.Values(){flags[i]=predicate(p)}
    return newSourceGhostTuple(newSourceGhostVector(flags))
}

// Original explicitGhostType.toTuple.isEmpty does not demand the
// independent lazy length. Only the retained source receiver admits it.
func ScopedSourceGhostTupleIsEmpty(ghost GhostType)bool{
    t,ok:=ghost.(*TupleGhostType)
    if !ok || t==nil || t.source==nil{panic(sourceGhostVectorUnavailable{})}
    return len(t.sourceOwner().vector.values)==0
}

// Selected original toTuple result retains the same private Vector.
type ScopedSourceGhostFlags struct{vector sourceGhostVector}
func ScopedSourceGhostTuple(ghost GhostType)ScopedSourceGhostFlags{
    t,ok:=ghost.(*TupleGhostType)
    if !ok || t==nil || t.source==nil{panic(sourceGhostVectorUnavailable{})}
    return ScopedSourceGhostFlags{vector:t.sourceOwner().vector}
}
func(v ScopedSourceGhostFlags)Len()int{
    if !v.vector.bound(){panic(sourceGhostVectorUnavailable{})}
    return len(v.vector.values)
}
func(v ScopedSourceGhostFlags)At(i int)bool{
    if !v.vector.bound(){panic(sourceGhostVectorUnavailable{})}
    return v.vector.values[i]
}
