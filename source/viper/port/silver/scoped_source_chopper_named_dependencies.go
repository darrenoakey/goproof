// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala860–883/934–941 selected ordinary named members.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceChopperConcatNodeIterable(left SourceDomainSeq[Node],root Node)(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 if !left.known()||!sourcePureFunctionNodeOwned(root){return no,false}
 // Original ++ f.result (Node is Iterable), retained prefix before
 // independent actual complete Queue iterator construction for suffix.
 if left.list.Known(){
    rest:=left.list
    var it *sourceProgramNodeIterator
    v,k:=sourcewriterlist.FromIteratorQualified(func()(Node,bool,bool){
       if !rest.IsEmpty(){n:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest);return n,true,true}
       if it==nil{var k bool;it,k=sourceProgramIterator(root);if !k{return nil,false,false}}
       return it.next()
    });return SourceDomainSeqList(v),k
 }
 values:=make([]Node,0,left.vector.Len())
 for i:=0;i<left.vector.Len();i++{values=append(values,left.vector.At(i))}
 it,k:=sourceProgramIterator(root);if !k{return no,false}
 for{n,more,k:=it.next();if !k{return no,false};if !more{break};values=append(values,n)}
 out,k:=sourcewritervec.BuildFrom(left.vector,values);return SourceDomainSeqVector(out),k
}
func sourceChopperJoinDependencies[A any](left sourcewriterlist.List[*sourceChopperEdge[Vertex]],children SourceDomainSeq[A],asNode func(A)(Node,bool),vertex Vertex)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
 var no SourceDomainSeq[*sourceChopperEdge[Vertex]]
 tail,k:=sourceChopperSeqFlatMap(children,func(a A)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
    n,k:=asNode(a);if !k{return no,false}
    v,k:=sourceChopperDependenciesToChildren(n,vertex);return SourceDomainSeqList(v),k
 });if !k{return no,false}
 return sourceDomainConcat(SourceDomainSeqList(left),tail)
}
func sourceChopperMemberDependencies(p *Program,m Member)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){
 var no SourceDomainSeq[*sourceChopperEdge[Vertex]]
 def,k:=sourceChopperNamedMemberVertex(p,m,false);if !k{return no,false}
 use,k:=sourceChopperNamedMemberVertex(p,m,true);if !k{return no,false}
 var usage SourceDomainSeq[*sourceChopperEdge[Vertex]]
 node,k:=m.(Node);if !k{return no,false}
 switch x:=m.(type){
 case *Method:
    left,k:=sourceChopperDependenciesToChildren(node,def);if !k{return no,false}
    contracts,k:=sourceTerminationMethodContractsOf(x);if !k{return no,false}
    pres,k:=sourceDomainCovariant[Exp,Node](contracts.pres);if !k{return no,false}
    posts,k:=sourceDomainCovariant[Exp,Node](contracts.posts);if !k{return no,false}
    children,k:=sourceDomainConcat(pres,posts);if !k{return no,false}
    fields,k:=sourceProgramMethodCallFields(x);if !k{return no,false}
    args,k:=sourceDomainCovariant[*LocalVarDecl,Node](fields.args);if !k{return no,false}
    children,k=sourceDomainConcat(children,args);if !k{return no,false}
    returns,k:=sourceDomainCovariant[*LocalVarDecl,Node](fields.returns);if !k{return no,false}
    children,k=sourceDomainConcat(children,returns);if !k{return no,false}
    usage,k=sourceChopperJoinDependencies(left,children,func(n Node)(Node,bool){return n,true},use);if !k{return no,false}
 case *Predicate:
    left,k:=sourceChopperDependenciesToChildren(node,def);if !k{return no,false}
    args,_,k:=sourceProgramPredicateCallFields(x);if !k{return no,false}
    usage,k=sourceChopperJoinDependencies(left,args,func(n *LocalVarDecl)(Node,bool){return n,true},use);if !k{return no,false}
 case *Function:
    left,k:=sourceChopperDependenciesToChildren(node,def);if !k{return no,false}
    contracts,k:=sourceFunctionContractFieldsOf(x);if !k{return no,false}
    pres,k:=sourceDomainCovariant[Exp,Node](contracts.pres);if !k{return no,false}
    posts,k:=sourceDomainCovariant[Exp,Node](contracts.posts);if !k{return no,false}
    children,k:=sourceDomainConcat(pres,posts);if !k{return no,false}
    formal,k:=sourceProgramFunctionFormalArgs(x);if !k{return no,false}
    args,k:=sourceDomainCovariant[*LocalVarDecl,Node](formal);if !k{return no,false}
    children,k=sourceDomainConcat(children,args);if !k{return no,false}
    children,k=sourceChopperConcatNodeIterable(children,x.Result());if !k{return no,false}
    usage,k=sourceChopperJoinDependencies(left,children,func(n Node)(Node,bool){return n,true},use);if !k{return no,false}
    // Original two dependency operands before AnnotationInfo guard.
    annotation,k:=sourcePluginUniqueInfo[*AnnotationInfo](x.Info(),make(map[*ConsInfo]bool));if !k{return no,false}
    opaque:=false
    if annotation.IsDefined(){opaque,k=annotation.Get().ScopedSourceMap1Contains("opaque");if !k{return no,false}}
    optional:=sourcewriterlist.Nil[*sourceChopperEdge[Vertex]]()
    if !opaque{optional=sourcewriterlist.Literal(sourceNewChopperEdge(use,def))}
    usage,k=sourceDomainConcat(usage,SourceDomainSeqList(optional));if !k{return no,false}
 case *Field:
    v,k:=sourceChopperDependenciesToChildren(node,def);if !k{return no,false};usage=SourceDomainSeqList(v)
 case *Domain:
    usage,k=sourceChopperDomainDependencies(x);if !k{return no,false}
 default:return no,false
 }
 // Original two fresh Tuple2 in strict singleton-family Seq before
 // independent concat, duplicates retained (Field def/use equal).
 always:=sourcewriterlist.Literal(sourceNewChopperEdge(def,Vertex(Always)),sourceNewChopperEdge(use,Vertex(Always)))
 return sourceDomainConcat(usage,SourceDomainSeqList(always))
}
