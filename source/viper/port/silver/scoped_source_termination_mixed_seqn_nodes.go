// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Nodes.scala63 Seqn statements ++ local declarations.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationMixedSeqnNodes(x *Seqn)(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 o,k:=sourceTerminationSeqnFields(x);if !k{return no,false};f:=o.fields
 ss,k:=sourceDomainCovariant[Stmt,Node](f.statements);if !k{return no,false}
 // Original localVarDeclsOf(scopedSeqnDeclarations) strict collect
 // on actual retained receiver, not a covariant view of its elements.
 var ds SourceDomainSeq[*LocalVarDecl]
 if f.declarations.list.Known(){
    v:=sourcewriterlist.Collect(f.declarations.list,func(d Declaration)(*LocalVarDecl,bool){x,k:=d.(*LocalVarDecl);return x,k})
    ds=SourceDomainSeqList(v)
 }else{
    v,k:=sourcewritervec.CollectQualified(f.declarations.vector,func(d Declaration)(*LocalVarDecl,bool,bool){x,k:=d.(*LocalVarDecl);return x,k,true});if !k{return no,false}
    ds=SourceDomainSeqVector(v)
 }
 locals,k:=sourceDomainCovariant[*LocalVarDecl,Node](ds);if !k{return no,false}
 return sourceDomainConcat(ss,locals)
}
