// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected Outline body Innermost Seqn(backAssignments,Nil).
package scalasilver

import(
    "gobra-direct/viper/deps/sourcewritervec"
    vpr "gobra-direct/viper/silver"
)

func sourceOutlineTransformBackAssignments(seqn *vpr.Seqn,active map[vpr.Node]bool)(vpr.Node,bool){
    if active[seqn]{return nil,false}
    active[seqn]=true
    defer delete(active,seqn)
    original,known:=vpr.ScopedSourceMethodBackAssignmentChildren(seqn)
    if !known{return nil,false}
    mapped,known:=sourcewritervec.Map(original,func(stmt vpr.Stmt)(vpr.Stmt,bool){
        result,known:=sourceOutlineTransformOccurrence(stmt,active,nil,nil,nil,true)
        if !known{return nil,false}
        field,ok:=result.(*vpr.FieldAssign);return field,ok
    })
    if !known{return nil,false}
    same,known:=vpr.ScopedSourceMethodBackAssignmentChildrenEqual(seqn,mapped,func(a,b vpr.Stmt)(bool,bool){return sourceOutlineWriterStmtEqual(a,b)})
    if !known{return nil,false}
    if same{return seqn,true}
    return vpr.ScopedSourceRebuildMethodBackAssignments(seqn,mapped)
}
func sourceOutlineBackAssignmentEqual(a,b *vpr.Seqn,active map[sourceOutlineStmtPair]bool)(bool,bool){
    av,ak:=vpr.ScopedSourceMethodBackAssignments(a)
    bv,bk:=vpr.ScopedSourceMethodBackAssignments(b)
    if !ak||!bk{return false,false}
    if a==b{return true,true}
    pair:=sourceOutlineStmtPair{a,b}
    if active[pair]{return false,false}
    active[pair]=true
    defer delete(active,pair)
    same,known:=sourcewritervec.Same(av,bv)
    if !known||same{return same,known}
    if av.Len()!=bv.Len(){return false,true}
    for i:=0;i<av.Len();i++{
        same,known=sourceOutlineWriterStmtEqualActive(av.At(i),bv.At(i),active)
        if !known||!same{return same,known}
    }
    // Both source declaration fields are the same canonical Nil.
    return true,true
}
