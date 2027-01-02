/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Modified 2027-01-01: selected original Kiama 2.3.0 Messaging.scala
// 65–85,121–134 constructor/factory with retained Message occurrence.
// Scala 2.13.18 strictOptimizedFlatMap and Vector concat source model
// retains each original Message reference, canonical empty / fresh
// nonempty result; publication interoperability review remains required.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
)

type sourceGhostMessage struct{value sourcebase.Message}
type sourceGhostMessageVectorCell struct{_ byte}
type sourceGhostMessagesVector struct{
    identity any
    messages []*sourceGhostMessage
}
func sourceGhostEmptyMessages()sourceGhostMessagesVector{
    return sourceGhostMessagesVector{identity:ast.SourceCanonicalVector0Reference()}
}
func(v sourceGhostMessagesVector)len()int{
    if len(v.messages)==0{
        if v.identity!=ast.SourceCanonicalVector0Reference(){panic(scopedReceiverCollectionUnavailable{stage:"actual empty source Messages Vector"})}
    }else{
        cell,ok:=v.identity.(*sourceGhostMessageVectorCell)
        if !ok||cell==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual source Messages Vector"})}
    }
    return len(v.messages)
}
// Original message(value,label,Error,cond) constructs the actual one
// Message only when true; error's arguments remain strict.
func sourceGhostError(subject any,label string,cond bool)sourceGhostMessagesVector{
    if !cond{return sourceGhostEmptyMessages()}
    msg:=&sourceGhostMessage{value:sourcebase.Message{Subject:subject,Label:label,Severity:sourcebase.Error}}
    return sourceGhostMessagesVector{identity:&sourceGhostMessageVectorCell{},messages:[]*sourceGhostMessage{msg}}
}
// Native API projection only, never an inverse source owner witness.
func(v sourceGhostMessagesVector)values()[]sourcebase.Message{
    values:=make([]sourcebase.Message,v.len())
    for i,m:=range v.messages{
        if m==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual source Message"})}
        values[i]=m.value
    }
    return values
}
type sourceGhostMessagesBuilder struct{
    self *sourceGhostMessagesBuilder
    messages []*sourceGhostMessage
    done bool
}
func newSourceGhostMessagesBuilder()*sourceGhostMessagesBuilder{
    b:=&sourceGhostMessagesBuilder{}
    b.self=b
    return b
}
func(b *sourceGhostMessagesBuilder)addAll(v sourceGhostMessagesVector){
    if b==nil||b.self!=b||b.done{panic(scopedReceiverCollectionUnavailable{stage:"actual source Messages builder"})}
    if v.len()==0{return}
    if int64(len(b.messages))+int64(v.len())>int64(1<<31-1){panic(scopedReceiverCollectionUnavailable{stage:"source signed Vector size"})}
    b.messages=append(b.messages,v.messages...)
}
func(b *sourceGhostMessagesBuilder)result()sourceGhostMessagesVector{
    if b==nil||b.self!=b||b.done{panic(scopedReceiverCollectionUnavailable{stage:"actual source Messages builder result"})}
    b.done=true
    if len(b.messages)==0{return sourceGhostEmptyMessages()}
    return sourceGhostMessagesVector{identity:&sourceGhostMessageVectorCell{},messages:b.messages}
}
func sourceGhostMessageConcat(left,right sourceGhostMessagesVector)sourceGhostMessagesVector{
    // Vector.appendedAll first demands suffix knownSize. Empty suffix
    // returns the exact left; otherwise empty left returns Vector.from
    // of the exact right. Two nonempty operands produce fresh output.
    if right.len()==0{left.len();return left}
    if left.len()==0{return right}
    b:=newSourceGhostMessagesBuilder()
    b.addAll(left)
    b.addAll(right)
    return b.result()
}
