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

// Modified 2027-01-01: selected Go source translation of the exact
// Scala 2.13.18 one-element reference varargs and ArraySeq zip/tabulate,
// strict flatMap and toVector result path needed by Gobra
// GhostWellDef.scala63. Original Scala licence and notices remain
// in viper/port/licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// No arbitrary native array/ArraySeq backing or compiler parity claim.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)

// UnCurry.transformVarargs creates a fresh reference ArrayValue;
// Definitions.wrapVarargsArrayMethodName selects wrapRefArray;
// ScalaRunTime.wrapRefArray returns a fresh immutable ArraySeq.ofRef.
// One-element selected inputs only; no arbitrary slice promotion.
type sourceGhostOneArraySeq[T any]struct{array *[1]T}
func newSourceGhostOneArraySeq[T any](value T)*sourceGhostOneArraySeq[T]{
    array:=&[1]T{value}
    return &sourceGhostOneArraySeq[T]{array:array}
}
func(v *sourceGhostOneArraySeq[T])at0()T{return v.array[0]}

type sourceGhostVarargsPair struct{
    right ast.PExpression
    left ast.PAssignee
}
type sourceGhostObjectArrayBuffer struct{values []*sourceGhostMessage}
type sourceGhostObjectArray struct{values []*sourceGhostMessage}
type sourceGhostVarargsMessagesArraySeq struct{array *sourceGhostObjectArray}

func(a scopedGhostAssignments)sourceSingleAssigneeIn(s *sourcebase.AttributeScope,right ast.PExpression,left ast.PAssignee)sourceGhostMessagesVector{
    // Original ghostAssignableToAssignee(right)(left) constructs two
    // separate fresh varargs ofRef arrays in parameter-list order.
    rights:=newSourceGhostOneArraySeq(right)
    lefts:=newSourceGhostOneArraySeq(left)
    // Repeated forwarding through :_* passes those same Seq objects.
    if property.NonStrictAssignMode(len(lefts.array),len(rights.array))!=property.Single{
        panic(scopedReceiverCollectionUnavailable{stage:"actual compound single assignment"})
    }
    // Selected ArraySeq.zip(ArraySeq) uses tabulate: complete the one
    // actual pair carrier before creating the flatMap builder.
    pairArray:=new([1]*sourceGhostVarargsPair)
    pairArray[0]=&sourceGhostVarargsPair{right:rights.at0(),left:lefts.at0()}
    pairs:=&sourceGhostOneArraySeq[*sourceGhostVarargsPair]{array:pairArray}

    // Actual iterableFactory = ArraySeq.untagged with ClassTag.Any.
    // Strict flatMap builds a separate ArrayBuffer; selected actual
    // callback returns its own retained Messages Vector.
    buffer:=&sourceGhostObjectArrayBuffer{values:make([]*sourceGhostMessage,0,16)} // original ArrayBuffer.DefaultInitialSize
    p:=pairs.at0()
    messages:=a.sourceAssigneeMessageIn(s,a.ghost.ResultTypingIn(s,p.right).IsGhost(),p.left)
    if messages.len()>2{panic(scopedReceiverCollectionUnavailable{stage:"actual compound assignee message cardinality"})}
    for _,m:=range messages.messages{buffer.values=append(buffer.values,m)}
    // ArrayBuffer.toArray allocates the final exact-size Object array;
    // unsafeWrapArray then creates the actual ofRef ArraySeq result.
    array:=&sourceGhostObjectArray{values:make([]*sourceGhostMessage,len(buffer.values))}
    copy(array.values,buffer.values)
    result:=&sourceGhostVarargsMessagesArraySeq{array:array}

    // Vector.from(ArraySeq) knownSize=0 => canonical Vector0.
    // Positive selected <=2, ofRef with ClassTag.Any runtime Object
    // (= AnyRef) takes the original array, not a copied Vector builder.
    if len(result.array.values)==0{return sourceGhostEmptyMessages()}
    return sourceGhostMessagesVector{identity:&sourceGhostMessageVectorCell{},messages:result.array.values}
}
