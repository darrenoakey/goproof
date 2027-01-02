// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// MacroExpander.scala26–33/520–529 actual selected no-macro guard,
// Visitor.existsDefined original pre-order source PNode child demand.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceMacroMayInvolve(p *PProgram)(bool,bool){
    active:=make(map[PNode]bool)
    var visit func(PNode)(bool,bool)
    visit=func(n PNode)(bool,bool){
        if !sourcePNodeOwned(n)||active[n]{return false,false}
        active[n]=true;defer delete(active,n)
        // Original guard current node before requesting subs.
        if _,define:=n.(*PDefine);define{return true,true}
        switch x:=n.(type){
        case *PMacroType:return true,true
        case *PAssign:
            o,k:=sourcePAssignmentFields(x);if !k{return false,false}
            targets,k:=sourcePDelimitedToSeq(o.targets);if !k{return false,false}
            if !sourcewriterlist.Forall(targets,func(t PAssignTarget)bool{_,isCall:=t.(*PCall);return !isCall}){return true,true}
        }
        children,k:=sourceGetPNodeSubnodes(n);if !k{return false,false}
        for i:=0;i<children.Len();i++{
            found,k:=visit(children.At(i));if !k||found{return found,k}
        }
        return false,true
    }
    return visit(p)
}
