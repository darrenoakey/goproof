// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned Scala 2.13.18 StrictOptimizedSeqOps.scala24–33, mutable
// HashSet.scala38–51,61–71,88–91,153–173,251–292,351–354,425–428.
// Actual finite first-occurrence distinct membership source path for
// TerminationDomainTransformer.scala50–56. Not a generic collection
// replacement, iterator ordering claim or native Go map dedup.
package transformers

import (
    "unicode/utf8"
    "gobra-direct/util"
    vpr "gobra-direct/viper/silver"
)

type sourceMeasureSeenNode[A any] struct{
    value A
    hash int32
    next *sourceMeasureSeenNode[A]
}
type sourceMeasureSeen[A any] struct{
    table []*sourceMeasureSeenNode[A]
    count int
    threshold int
    hash func(A)(uint32,bool)
    equal func(A,A)(bool,bool)
}
func newSourceMeasureSeen[A any](hash func(A)(uint32,bool),equal func(A,A)(bool,bool))*sourceMeasureSeen[A]{
    return &sourceMeasureSeen[A]{table:make([]*sourceMeasureSeenNode[A],16),threshold:12,hash:hash,equal:equal}
}

// Actual HashSet growTable doubles the table and splits each linked
// bucket by the old length bit, preserving source sorted-hash linked
// order in low/high sublists. Do not recompute any key hash or equality.
func (s *sourceMeasureSeen[A]) grow()bool{
    oldLen:=len(s.table)
    if oldLen>=1<<30{return false} // no representable doubled JVM array
    newLen:=oldLen*2
    s.threshold=newLen-newLen/4 // source exact size.toDouble * .75
    table:=make([]*sourceMeasureSeenNode[A],newLen)
    copy(table,s.table)
    for i:=0;i<oldLen;i++{
        var low,high *sourceMeasureSeenNode[A]
        loTail,hiTail:=&low,&high
        for node:=table[i];node!=nil;{
            next:=node.next
            node.next=nil
            if uint32(node.hash)&uint32(oldLen)==0{
                *loTail=node;loTail=&node.next
            }else{
                *hiTail=node;hiTail=&node.next
            }
            node=next
        }
        table[i],table[i+oldLen]=low,high
    }
    s.table=table
    return true
}

// Source add grows BEFORE computeHash even on a possible duplicate,
// then inserts by signed improved hash ascending. Only matching
// improved hashes ask incoming == stored. Duplicate returns false and
// leaves the original representative; output builder keeps first.
func (s *sourceMeasureSeen[A]) add(value A)(bool,bool){
    if s.count+1>=s.threshold&&!s.grow(){return false,false}
    raw,known:=s.hash(value)
    if !known{return false,false}
    hash:=int32(raw^(raw>>16))
    index:=uint32(hash)&uint32(len(s.table)-1)
    link:=&s.table[index]
    for *link!=nil&&(*link).hash<=hash{
        if (*link).hash==hash{
            equal,known:=s.equal(value,(*link).value)
            if !known{return false,false}
            if equal{return false,true}
        }
        link=&(*link).next
    }
    *link=&sourceMeasureSeenNode[A]{value,hash,*link}
    s.count++
    return true,true
}

func sourceMeasureDistinct[A any](values []A,hash func(A)(uint32,bool),equal func(A,A)(bool,bool))([]A,bool){
    seen:=newSourceMeasureSeen(hash,equal)
    var result []A
    for _,value:=range values{
        added,known:=seen.add(value)
        if !known{return nil,false}
        if added{result=append(result,value)}
    }
    return result,true
}

// Actual source measureTypes.flatten.distinct, then ALL type2Import
// calls, THEN mapped imports.distinct. Both distinct stages use the
// closed source product/string laws and source HashSet membership.
// Source sequence is a value projection; not a retained Seq object.
func sourceDistinctMeasureImports(measureTypes [][]vpr.Type)([]string,bool){
    var flattened []vpr.Type
    for _,types:=range measureTypes{flattened=append(flattened,types...)}
    types,known:=sourceMeasureDistinct(flattened,sourceMeasureTypeHash,sourceMeasureTypeEqual)
    if !known{return nil,false}
    mapped:=make([]string,len(types))
    for i,t:=range types{mapped[i]=type2Import(t)}
    return sourceMeasureDistinct(mapped,util.ScalaUTF16StringHash,func(a,b string)(bool,bool){
        if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
        return a==b,true
    })
}
