// Source: Scala 2.13.18 StrictOptimizedSeqOps.scala intersect,
// Seq.scala967–975 occCounts, mutable.HashMap.updateWith.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// Selected standard strict List intersect ordered values.
package scalachamp

// Actual strict List.intersect: early empty returns Nil; otherwise
// count every right occurrence before iterating the entire left list.
// In particular .nonEmpty on this strict result does not authorize an
// early first membership match, nor an unqualified Set shortcut.
func IntersectStrictList[A any](left,right []A,ops *Ops[A])([]A,bool){
    if len(left)==0||len(right)==0{return nil,true}
    if !ops.valid()||uint64(len(left))>uint64(1<<31-1)||uint64(len(right))>uint64(1<<31-1){return nil,false}
    occ:=&groupTable[A,int32]{table:make([]*groupNode[A,int32],16),threshold:12,keys:ops}
    for _,y:=range right{
        if !occurrenceUpdateWith(occ,y,func(n int32,found bool)(int32,bool){
            if !found{return 1,true};return n+1,true
        }){return nil,false}
    }
    var out []A
    for _,x:=range left{
        if !occurrenceUpdateWith(occ,x,func(n int32,found bool)(int32,bool){
            if !found{return 0,false}
            out=append(out,x)
            if n==1{return 0,false};return n-1,true
        }){return nil,false}
    }
    return out,true
}
