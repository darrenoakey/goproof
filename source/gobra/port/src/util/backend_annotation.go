// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/BackendAnnotation.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import "reflect"

// SourceBackendAnnotationValues is the projection-only interface of the
// actual frontend BackendAnnotation value Vector. Only the selected
// frontend desugar caller supplies its concrete retained carrier; no
// generic interface identity law is asserted.
type SourceBackendAnnotationValues interface{
    Len() int
    Values() []string
    SourceBackendAnnotationValueAt(int)(string,bool)
    IsSourceBackendAnnotationValuesVector()
    SourceBackendAnnotationValuesBound() bool
    SameSourceBackendAnnotationValues(SourceBackendAnnotationValues)(bool,bool)
}

type BackendAnnotation struct {
    key string
    values []string
    sourceValues SourceBackendAnnotationValues
    sourceOwner *BackendAnnotation
}

func NewBackendAnnotation(key string, values []string) BackendAnnotation {
	return BackendAnnotation{key: key, values: append([]string(nil), values...)}
}

func (a BackendAnnotation) Key() string      { return a.key }
func (a BackendAnnotation) Values() []string {
    if a.sourceValues!=nil{return a.sourceValues.Values()}
    return append([]string(nil),a.values...)
}

// Actual source Desugar constructor receives the original Vector
// occurrence unchanged. Its source values are not read at construction.
// Bind the concrete fresh annotation owner before publication. Ordinary
// construction remains independent and cannot acquire a source witness.
// The frontend imports util, so importing its concrete type here
// would create a cycle. Its exact named nonpointer Go type identity
// is checked before invoking any interface method; no arbitrary
// implementation or typed-nil pointer can self-attest the witness.
func sourceBackendAnnotationValuesConcrete(values SourceBackendAnnotationValues)bool{
    t:=reflect.TypeOf(values)
    return t!=nil&&t.Kind()==reflect.Struct&&
        t.PkgPath()=="gobra-direct/ast/frontend"&&
        t.Name()=="SourceBackendAnnotationValuesVector"
}

func NewScopedSourceBackendAnnotation(key string,values SourceBackendAnnotationValues)(*BackendAnnotation,bool){
    if !sourceBackendAnnotationValuesConcrete(values)||!values.SourceBackendAnnotationValuesBound(){return nil,false}
    annotation:=&BackendAnnotation{key:key,sourceValues:values}
    annotation.sourceOwner=annotation
    return annotation,true
}

// Actual retained value carrier for downstream source AnnotationInfo.
// No copied/unbound annotation is admitted as owner and no equality of
// interface values or native slice pointers supplies Vector identity.
func(a *BackendAnnotation) ScopedSourceValues()(SourceBackendAnnotationValues,bool){
    if a==nil||a.sourceOwner!=a||!sourceBackendAnnotationValuesConcrete(a.sourceValues)||!a.sourceValues.SourceBackendAnnotationValuesBound(){return nil,false}
    return a.sourceValues,true
}

func(a *BackendAnnotation) sourceProductValues()([]string,bool){
    if a==nil{return nil,false}
    if a.sourceValues==nil{return a.values,true}
    v,known:=a.ScopedSourceValues()
    if !known{return nil,false}
    return v.Values(),true
}


// An ordinary preexisting annotation remains in the earlier product
// domain. A selected source annotation copied away from its constructor
// owner cannot supply a source product identity or values witness.
func(a *BackendAnnotation) sourceProductOwnerAdmitted()bool{
    return a!=nil&&(a.sourceValues==nil||
        (a.sourceOwner==a&&sourceBackendAnnotationValuesConcrete(a.sourceValues)&&a.sourceValues.SourceBackendAnnotationValuesBound()))
}
