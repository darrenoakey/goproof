// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra ConstantPropagation.scala:18–44.
// Actual source typed table path, not selected by ordinary Transform.
package transform

import in "gobra-direct/ast/ast_internal"

// scopedConstantPropagation uses the same source split-rule producer
// as ordinary propagate, including actual GlobalConst structural
// guard and r.withInfo(c.info). The typed map operations and member
// projection are evaluated in the original source order. Technical
// unknowns are never caught as source missing-constant Violations.
func scopedConstantPropagation(p *in.Program)(*in.Program,bool){
    if p==nil{return nil,false}
    var constDecls,noConstDecls []in.Member
    // Original partition traverses the source member vector once,
    // retaining encounter order of each result.
    for _,m:=range p.Members{
        if _,ok:=m.(*in.GlobalConstDecl);ok{constDecls=append(constDecls,m)}else{noConstDecls=append(noConstDecls,m)}
    }
    // The five original mapValues views are evaluated by toMap in
    // LookupTable constructor-argument order; do not deduplicate a
    // member that appears in the table and later in members.map.
    newTable,known:=scopedConstantPropagationTable(p.Table,func(n in.Node)(in.Node,bool){
        return propagate(constDecls,n),true
    })
    if !known{return nil,false}
    members:=make([]in.Member,len(noConstDecls))
    for i,m:=range noConstDecls{
        value,known:=propagate(constDecls,m).(in.Member)
        if !known{return nil,false}
        members[i]=value
    }
    return in.NewProgram(p.Types,members,newTable,p.Info),true
}
