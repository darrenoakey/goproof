// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2023 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/util/VprInfo.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
// BackendAnnotation is bound to the ported gobra-direct/util package (port/src/util/backend_annotation.go).
package util

import (
	gobrautil "gobra-direct/util"
    "gobra-direct/viper/deps/sourcewritervec"
	"gobra-direct/viper/rt"
	ast "gobra-direct/viper/silver"
)

// VprInfo is the Go port of object VprInfo. Scala object members become package-level functions.

// MaybeAttachOpaque attaches the "opaque" backend annotation when isOpaque is true.
func MaybeAttachOpaque(info ast.Info, isOpaque bool) ast.Info {
	if isOpaque {
		return attachKeyAnnotation(info, "opaque")
	}
	return info
}

// MaybeAttachReveal attaches the "reveal" backend annotation when reveal is true.
func MaybeAttachReveal(info ast.Info, reveal bool) ast.Info {
	if reveal {
		return attachKeyAnnotation(info, "reveal")
	}
	return info
}

// attachKeyAnnotation corresponds to private def attachBackendAnnotation(info, key, values*).
func attachKeyAnnotation(info ast.Info, key string, values ...string) ast.Info {
	annotation := ast.NewAnnotationInfo(rt.MapOf(rt.T2(key, values)))
	return ast.NewConsInfo(annotation, info)
}

// backendAnnotationToInfo corresponds to private def backendAnnotationToInfo.
func backendAnnotationToInfo(a gobrautil.BackendAnnotation) *ast.AnnotationInfo {
	return ast.NewAnnotationInfo(rt.MapOf(rt.T2(a.Key(), a.Values())))
}

// attachBackendAnnotation corresponds to private def attachBackendAnnotation(a, info).
func attachBackendAnnotation(a gobrautil.BackendAnnotation, info ast.Info) ast.Info {
	modeAnnotation := backendAnnotationToInfo(a)
	return ast.NewConsInfo(modeAnnotation, info)
}

// AttachAnnotations folds the annotations onto info, preserving the Scala recursion order
// (head first, then the tail applied to the accumulated info).
func AttachAnnotations(as []gobrautil.BackendAnnotation, info ast.Info) ast.Info {
	if len(as) == 0 {
		return info
	}
	return AttachAnnotations(as[1:], attachBackendAnnotation(as[0], info))
}


// Actual VprInfo.attachAnnotations Vector() arm. The existing internal
// pointer-occurrence vector is projected only for emptiness; its source
// empty arm returns the exact original Info. Nonempty source AnnotationInfo
// Map and retained values Vector/ConsInfo law is not represented by the
// ordinary native map/value-copy helper. Explicit technical unknown.
func ScopedSourceAttachEmptyAnnotations(as []*gobrautil.BackendAnnotation,info ast.Info)(ast.Info,bool){
    if len(as)!=0{return nil,false}
    return info,true
}


// Actual selected nonempty VprInfo.attachAnnotations source recursion,
// prepare only: head annotation first, real source Map1 with retained
// Vector then real bounded ConsInfo constructor; next tail afterward.
// Source AnnotationInfo's downstream Values/ProductElements are still
// rejected, so the prepared result must not publish a member yet.
func ScopedSourcePrepareAnnotationInfo(as []*gobrautil.BackendAnnotation,info ast.Info)(ast.Info,bool){
    if len(as)==0{return info,true}
    a:=as[0]
    if a==nil{return nil,false}
    key:=a.Key()
    values,known:=a.ScopedSourceValues()
    if !known{return nil,false}
    mode,known:=ast.NewScopedSourceAnnotationInfoMap1(key,values)
    if !known{return nil,false}
    cons,known:=ast.NewScopedSourceAnnotationConsInfo(mode,info)
    if !known{return nil,false}
    return ScopedSourcePrepareAnnotationInfo(as[1:],cons)
}

// Actual selected zero repeated-argument VprInfo compiler site. This
// source Map1's value is canonical immutable Nil, not a Vector0 or
// an ArraySeq. Keep ordinary MaybeAttach... unchanged.
func scopedSourceMaybeAttachKey(info ast.Info,key string,attach bool)ast.Info{
    if !attach{return info}
    annotation,known:=ast.NewScopedSourceAnnotationInfoEmptyVarargs(key)
    if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source key-only annotation"})}
    cons,known:=ast.NewScopedSourceAnnotationConsInfo(annotation,info)
    if !known{panic(ast.SourceAnnotationInfoUnavailable{Stage:"actual source key-only annotation ConsInfo"})}
    return cons
}
func ScopedSourceMaybeAttachOpaque(info ast.Info,opaque bool)ast.Info{return scopedSourceMaybeAttachKey(info,"opaque",opaque)}
func ScopedSourceMaybeAttachReveal(info ast.Info,reveal bool)ast.Info{return scopedSourceMaybeAttachKey(info,"reveal",reveal)}

// Actual VprInfo.attachAnnotations(as.tail,attachBackendAnnotation(
// as.head,info)): after the empty extractor, evaluate the original
// tail argument FIRST, then the head's retained key/values and new
// source Map1/ConsInfo, then recurse with both completed arguments.
// This selected helper retains actual Vector tail observations; unlike
// the prior preparation-only slice projection, it cannot infer a
// Vector owner from a native []BackendAnnotation.
func ScopedSourceAttachAnnotationVector(as sourcewritervec.SourceWriterEffectVector[*gobrautil.BackendAnnotation],info ast.Info)(ast.Info,bool){
    if !as.Known(){return nil,false}
    if as.Len()==0{return info,true}
    tail,known:=sourcewritervec.Tail(as)
    if !known{return nil,false}
    a:=as.At(0)
    if a==nil{return nil,false}
    key:=a.Key()
    values,known:=a.ScopedSourceValues()
    if !known{return nil,false}
    mode,known:=ast.NewScopedSourceAnnotationInfoMap1(key,values)
    if !known{return nil,false}
    cons,known:=ast.NewScopedSourceAnnotationConsInfo(mode,info)
    if !known{return nil,false}
    return ScopedSourceAttachAnnotationVector(tail,cons)
}
