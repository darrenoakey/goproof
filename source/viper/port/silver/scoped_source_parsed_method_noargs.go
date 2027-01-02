// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Consistency.scala179–193 and Ast.scala68–76 actual three independent
// iterator traversals; selected parsed List body node admission.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParsedMethodIterator(root Node)([]Node,bool){
 // Original mutable.Queue logical append order via Node.foreach,
 // full preorder before filtered iterator. Queue backing held.
 var queue []Node
 active:=make(map[Node]bool)
 var visit func(Node)bool
 visit=func(n Node)bool{
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false}
    active[n]=true;defer delete(active,n)
    queue=append(queue,n)
    children,known:=sourceParsedMethodLabelChildren(n);if !known{return false}
    return sourcewriterlist.Forall(children,visit)
 }
 if !visit(root){return nil,false};return queue,true
}
func sourceParsedMethodNoArgsReassigned(args sourcewriterlist.List[*LocalVarDecl],root *Seqn)(sourcewriterlist.List[*ConsistencyError],bool){
 return sourceMethodNoArgsReassigned(SourceDomainSeqList(args),root)
}
