// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// If a copy of the MPL was not distributed with this file, obtain it at
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 IdTyping.scala.
// The selected Vector bounds diagnostic below follows:
//
// Scala (https://www.scala-lang.org)
// Copyright EPFL and Lightbend, Inc. dba Akka
// Licensed under Apache License 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
// See the NOTICE file distributed with this work for additional information.
// Scala 2.13.18 Vector.scala:285,381–382,388–391 and
// collection/generic/CommonErrors.scala:indexOutOfBounds.
// Future publication/license interoperability review remains required.
package implementation

import (
    "fmt"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

// Exact Assign(InternalTupleT(ts)) outer extractor. Only owner-marked
// selected vectors have source size and indexed access qualified.
func scopedSourceIdTuple(typ st.Type)(*st.InternalTupleT,bool){
    assigned,ok:=st.Assign.Unapply(typ)
    if !ok{return nil,false}
    tuple,ok:=assigned.(*st.InternalTupleT)
    return tuple,ok
}
func scopedSourceIdTupleValid(typ st.Type,idx int)bool{
    tuple,ok:=scopedSourceIdTuple(typ)
    if !ok{return false}
    if tuple.ScopedSourceTupleVectorMarked(){
        vector,known:=tuple.ScopedSourceTupleVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ID assigned tuple owner"})}
        size,known:=vector.ScopedSourceSize()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ID assigned tuple size"})}
        // Original validity checks idx < size, not idx >= 0.
        return idx<size
    }
    // Genuinely unmarked existing projection is still unqualified.
    return idx<len(tuple.Ts())
}
func scopedSourceIdTupleEntry(typ st.Type,idx int)st.Type{
    if tuple,ok:=scopedSourceIdTuple(typ);ok{
        if tuple.ScopedSourceTupleVectorMarked(){
            vector,known:=tuple.ScopedSourceTupleVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ID assigned tuple owner"})}
            size,known:=vector.ScopedSourceSize()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual ID assigned tuple size"})}
            if idx<size{
                if idx<0{
                    // Source Vector0 overrides the common bounds message.
                    msg:=fmt.Sprintf("%d is out of bounds (empty vector)",idx)
                    if size!=0{msg=fmt.Sprintf("%d is out of bounds (min 0, max %d)",idx,size-1)}
                    panic(rt.NewThrowableOf("java.lang.IndexOutOfBoundsException",msg))
                }
                return vector.ScopedSourceAt(idx)
            }
        }else{
            // Existing truly unmarked projection remains unqualified,
            // preserving its original native path without source claim.
            entries:=tuple.Ts()
            if idx<len(entries){return entries[idx]}
        }
    }
    util.Violation(fmt.Sprintf("expected tuple but got %v",typ))
    return nil
}
