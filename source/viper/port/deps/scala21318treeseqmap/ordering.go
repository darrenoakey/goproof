/*
 * Scala (https://www.scala-lang.org)
 *
 * Copyright EPFL and Lightbend, Inc. dba Akka
 *
 * Licensed under Apache License 2.0
 * (http://www.apache.org/licenses/LICENSE-2.0).
 *
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */

// Modified 2026-12-31: selected immutable Ordering operations translated
// to Go for the concrete String key projection of TreeSeqMap.concat.
// Source Scala 2.13.18 TreeSeqMap.scala and BitOperations.scala.
// SHA256 1e3d22e1915a9c9bfc51affb0c381b7ea8318186cb2b3c7b074297fa4ef70239
// SHA256 828ce2a07a0df13e308112987e9d5dd6a16dea3be009662ca5d799af4fd1a644
// Exact LICENSE/NOTICE: ../../licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// SPDX-License-Identifier: Apache-2.0
package scala21318treeseqmap

import (
    "fmt"
    "math/bits"
    "gobra-direct/viper/rt"
)

type OrderingUnavailable struct{Stage string}
func(e OrderingUnavailable)Error()string{return e.Stage}

type orderingKind uint8
const(
    orderZero orderingKind=iota
    orderTip
    orderBin
)

// Retained source String key occurrence. Append does not compare
// String references; later binding lookup needs the original order key.
// Native node identity is retained for reused source Ordering occurrences.
type ordering struct{
    kind orderingKind
    ord int32
    value sourceString
    prefix,mask int32
    left,right *ordering
}

var orderingZero=&ordering{kind:orderZero}
func emptyOrdering()*ordering{return orderingZero}
func tip(ord int32,value sourceString)*ordering{return &ordering{kind:orderTip,ord:ord,value:value}}
func bin(prefix,mask int32,left,right *ordering)*ordering{
    return &ordering{kind:orderBin,prefix:prefix,mask:mask,left:left,right:right}
}

func orderZeroBit(i,mask int32)bool{return i&mask==0}
func orderMask(i,mask int32)int32{return i & (^(mask-1)^mask)}
func orderHasMatch(key,prefix,m int32)bool{return orderMask(key,m)==prefix}
func orderBranchMask(a,b int32)int32{
    x:=uint32(a^b)
    if x==0{return 0}
    return int32(uint32(1)<<uint(bits.Len32(x)-1))
}

func join(p1 int32,t1 *ordering,p2 int32,t2 *ordering)*ordering{
    m:=orderBranchMask(p1,p2)
    p:=orderMask(p1,m)
    if orderZeroBit(p1,m){return bin(p,m,t1,t2)}
    return bin(p,m,t2,t1)
}

func(o *ordering) ordinal()int32{
    if o==nil{panic(OrderingUnavailable{"nil source Ordering"})}
    switch o.kind{
    case orderZero:return 0
    case orderTip:return o.ord
    case orderBin:return o.right.ordinal()
    default:panic(OrderingUnavailable{"unknown source Ordering"})
    }
}

// TreeSeqMap.scala561-571. No appendInPlace or include/exclude claim.
func(o *ordering) append(ordinal int32,value sourceString)*ordering{
    if o==nil{panic(OrderingUnavailable{"nil source Ordering"})}
    switch o.kind{
    case orderZero:return tip(ordinal,value)
    case orderTip:
        if ordinal==o.ord{return tip(ordinal,value)}
        return join(ordinal,tip(ordinal,value),o.ord,o)
    case orderBin:
        p,m,l,r:=o.prefix,o.mask,o.left,o.right
        if !orderHasMatch(ordinal,p,m){return join(ordinal,tip(ordinal,value),p,o)}
        if orderZeroBit(ordinal,m){
            panic(rt.NewIllegalArgumentException(fmt.Sprintf("Append called with ordinal out of range: %d is not greater than current max ordinal %d",ordinal,o.ordinal())))
        }
        return bin(p,m,l,r.append(ordinal,value))
    default:panic(OrderingUnavailable{"unknown source Ordering"})
    }
}

// Actual fixed-depth iterator from source 374-417: one Tip and at most
// 32 Bins. Retain the source stack order; no sorting or key-map traversal.
type orderingIterator struct{
    index int
    buffer [33]*ordering
}
var emptyOrderingIterator=&orderingIterator{}
func(o *ordering) iterator()*orderingIterator{
    if o==nil{panic(OrderingUnavailable{"nil source Ordering iterator"})}
    if o==orderingZero{return emptyOrderingIterator}
    i:=&orderingIterator{}
    i.push(o)
    return i
}
func(i *orderingIterator) push(o *ordering){
    if o==nil||i.index>=len(i.buffer){panic(OrderingUnavailable{"invalid source Ordering iterator stack"})}
    i.buffer[i.index]=o
    i.index++
}
func(i *orderingIterator) pop()*ordering{
    i.index--
    return i.buffer[i.index]
}
func(i *orderingIterator) hasNext()bool{return i.index>0}
func(i *orderingIterator) next()sourceString{
    for{
        if !i.hasNext(){panic(rt.NewNoSuchElementException("next on empty iterator"))}
        o:=i.pop()
        switch o.kind{
        case orderBin:
            if o.left==nil||o.right==nil{panic(OrderingUnavailable{"nil source Ordering subtree"})}
            if o.left.kind==orderTip{
                i.push(o.right)
                return o.left.value
            }
            i.push(o.right)
            i.push(o.left)
        case orderTip:return o.value
        case orderZero:panic(rt.NewIllegalStateException("empty subtree not allowed"))
        default:panic(OrderingUnavailable{"unknown source Ordering"})
        }
    }
}

// TreeSeqMap.scala573-596 appendInPlace only for an unaliased Builder.
// None of these private mutable nodes may be reached from a published
// map before the builder's first result. This differs from append.
func(o *ordering) appendInPlace(ordinal int32,value sourceString)*ordering{
    return o.appendInPlace1(nil,ordinal,value)
}
func(o *ordering) appendInPlace1(parent *ordering,ordinal int32,value sourceString)*ordering{
    if o==nil{panic(OrderingUnavailable{"nil source Ordering appendInPlace"})}
    switch o.kind{
    case orderZero:return tip(ordinal,value)
    case orderTip:
        if o.ord>=ordinal{
            panic(rt.NewIllegalArgumentException(fmt.Sprintf("Append called with ordinal out of range: %d is not greater than current max ordinal %d",o.ord,o.ordinal())))
        }
        if parent==nil{return join(ordinal,tip(ordinal,value),o.ord,o)}
        parent.right=join(ordinal,tip(ordinal,value),o.ord,o)
        return parent
    case orderBin:
        p,m,r:=o.prefix,o.mask,o.right
        if !orderHasMatch(ordinal,p,m){
            b2:=join(ordinal,tip(ordinal,value),p,o)
            if parent!=nil{parent.right=b2;return parent}
            return b2
        }
        if orderZeroBit(ordinal,m){
            panic(rt.NewIllegalArgumentException(fmt.Sprintf("Append called with ordinal out of range: %d is not greater than current max ordinal %d",ordinal,o.ordinal())))
        }
        r.appendInPlace1(o,ordinal,value)
        return o
    default:panic(OrderingUnavailable{"unknown source Ordering appendInPlace"})
    }
}
