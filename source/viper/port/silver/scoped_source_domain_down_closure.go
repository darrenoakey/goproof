// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original DomainInstances.scala386–390 actual downClosure/downClosureGround.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceDomainDownClosure(t Type,ground bool,ops *scalachamp.Ops[Type],active map[Type]bool)(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if !sourceDomainGroundTypeKnown(t)||ops==nil||active[t]{return no,false}
    active[t]=true;defer delete(active,t)
    include:=true
    if ground{var k bool;include,k=sourceSelectedTypeConcrete(t);if !k{return no,false}}
    // Original left Set(t) or Set.empty fully constructed before
    // independent down1Types(t).flatMap(downClosure).
    left,k:=scalachamp.Empty(ops,scalachamp.SetFactory);if !k{return no,false}
    if include{b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!b.Add(t){return no,false};left=b.Result()}
    children,k:=sourceDomainDown1Types(t,ops);if !k{return no,false}
    // Original downClosureGround only applies isConcrete at root;
    // descendants call ordinary downClosure, not recursive ground filter.
    right,k:=scalachamp.FlatMapSetIterator(children,ops,func(child Type)(scalachamp.Set[Type],bool){
        return sourceDomainDownClosure(child,false,ops,active)
    });if !k{return no,false}
    return scalachamp.CompactSetConcatIterator(left,right)
}
func sourceDomainDownClosureGround(t Type,ops *scalachamp.Ops[Type])(scalachamp.Set[Type],bool){return sourceDomainDownClosure(t,true,ops,make(map[Type]bool))}
