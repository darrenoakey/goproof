// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Pinned Gobra BackendAnnotation.scala: case class BackendAnnotation
// (key: String, values: Vector[String]). Structural value law for actual
// internal Method/PureMethod first-list products; not a Vector identity law.
package util

import "unicode/utf8"

func ScopedSourceBackendAnnotationEqual(a,b *BackendAnnotation)(bool,bool){
    if !a.sourceProductOwnerAdmitted()||!b.sourceProductOwnerAdmitted(){return false,false}
    if a==b{return true,true}
    if !utf8.ValidString(a.key)||!utf8.ValidString(b.key){return false,false}
    if a.key!=b.key{return false,true}
    if a.sourceValues!=nil&&b.sourceValues!=nil{
        // Actual original Vector references can short circuit structural
        // equality before any element projection.
        same,known:=a.sourceValues.SameSourceBackendAnnotationValues(b.sourceValues)
        if !known{return false,false}
        if same{return true,true}
    }
    av,known:=a.sourceProductValues()
    if !known{return false,false}
    bv,known:=b.sourceProductValues()
    if !known{return false,false}
    if len(av)!=len(bv){return false,true}
    for i,v:=range av{
        w:=bv[i]
        if !utf8.ValidString(v)||!utf8.ValidString(w){return false,false}
        if v!=w{return false,true}
    }
    return true,true
}

func ScopedSourceBackendAnnotationSame(a,b *BackendAnnotation)(bool,bool){
    if !a.sourceProductOwnerAdmitted()||!b.sourceProductOwnerAdmitted(){return false,false}
    return a==b,true
}

func ScopedSourceBackendAnnotationHash(a *BackendAnnotation)(uint32,bool){
    if !a.sourceProductOwnerAdmitted(){return 0,false}
    key,ok:=ScalaUTF16StringHash(a.key)
    if !ok{return 0,false}
    av,known:=a.sourceProductValues()
    if !known{return 0,false}
    values:=make([]uint32,0,len(av))
    for _,v:=range av{
        h,known:=ScalaUTF16StringHash(v)
        if !known{return 0,false}
        values=append(values,h)
    }
    return ScalaCaseClassValueHash("BackendAnnotation",key,ScalaVectorValueHash(values))
}
