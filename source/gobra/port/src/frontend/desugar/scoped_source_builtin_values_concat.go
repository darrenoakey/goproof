// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Desugar.scala142–143 original Map.values Iterable concat, Scala
// 2.13.18 Iterable/Map/List source Apache License 2.0; notices held.
package desugar
import in "gobra-direct/ast/ast_internal"
// First generic Iterable.concat factory delegates to immutable Iterable,
// which constructs actual List. Subsequent List++non-List views use
// strict List builder; separate fresh positive List for each concat.
func sourceBuiltinFirstConcat(left,right func(func(in.Member)))*sourceAdditionalMemberList{
    var first,last *sourceAdditionalMemberList
    add:=func(m in.Member){
        c:=&sourceAdditionalMemberList{head:m}
        if first==nil{first=c}else{last.tail=c};last=c
    }
    left(add)
    right(add)
    return first
}
func sourceBuiltinListConcat(left *sourceAdditionalMemberList,right func(func(in.Member)))*sourceAdditionalMemberList{
    return sourceBuiltinFirstConcat(func(f func(in.Member)){
        for c:=left;c!=nil;c=c.tail{f(c.head)}
    },right)
}
