// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala1079–1098 actual selected NameAnalyser.run(p),
// Visitor.scala69–77 original down PF, child visits, up PF.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceNameAnalyserRun(x *NameAnalyser,p *PProgram)(bool,bool){
    if _,k:=sourcePProgramFields(p);!k{return false,false}
    state,k:=sourceNewNameCheckState(x,sourceoption.None[PNode](),nil);if !k{return false,false}
    active:=make(map[PNode]bool)
    var visit func(PNode)bool
    visit=func(n PNode)bool{
        if !sourcePNodeOwned(n)||active[n]{return false}
        active[n]=true;defer delete(active,n)
        if state.downDefined(n)&&!state.down(n){return false}
        children,k:=sourceGetPNodeSubnodes(n);if !k{return false}
        for i:=0;i<children.Len();i++{if !visit(children.At(i)){return false}}
        if state.upDefined(n)&&!state.up(n){return false}
        return true
    }
    if !visit(p){return false,false}
    // Original initialCurScope==null: skip continuation branch.
    return sourceNameAnalyserSuccess(x)
}
