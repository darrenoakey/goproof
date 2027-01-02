// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala404–432 and Nodes.scala Method product.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTerminationMixedMethodSlots(x *Method)([]any,bool){
 o,k:=sourceTerminationMethodFields(x);if !k{return nil,false};f:=o.fields
 a,k:=sourcePISequenceSlot(f.args);if !k{return nil,false}
 r,k:=sourcePISequenceSlot(f.returns);if !k{return nil,false}
 p,k:=sourcePISequenceSlot(f.pres);if !k{return nil,false}
 q,k:=sourcePISequenceSlot(f.posts);if !k{return nil,false}
 return []any{x.Name(),a,r,p,q,f.body},true
}
func sourceTerminationMixedMethodScopeEqual(a,b *Method,eq func(Node,Node)(bool,bool))(bool,bool){
 if eq==nil{return false,false}
 // Existing caller validated both actual product owners before this
 // comparison; original name first can decide mixed-family inequality.
 same,k:=SourceCauseStringEqual(a.Name(),b.Name());if !k||!same{return same,k}
 x,xk:=sourceTerminationMethodFields(a);y,yk:=sourceTerminationMethodFields(b);if !xk||!yk{return false,false}
 f,g:=x.fields,y.fields
 same,k=sourceLibrarySeqEqual(f.args,g.args,func(a,b *LocalVarDecl)(bool,bool){return eq(a,b)});if !k||!same{return same,k}
 same,k=sourceLibrarySeqEqual(f.returns,g.returns,func(a,b *LocalVarDecl)(bool,bool){return eq(a,b)});if !k||!same{return same,k}
 same,k=sourceLibrarySeqEqual(f.pres,g.pres,func(a,b Exp)(bool,bool){return eq(a,b)});if !k||!same{return same,k}
 same,k=sourceLibrarySeqEqual(f.posts,g.posts,func(a,b Exp)(bool,bool){return eq(a,b)});if !k||!same{return same,k}
 return sourceMethodBodyEqual(f.body,g.body,eq)
}
func sourceTerminationMixedMethodNodes(x *Method)(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 o,k:=sourceTerminationMethodFields(x);if !k{return no,false}
 f:=o.fields
 a,k:=sourceDomainCovariant[*LocalVarDecl,Node](f.args);if !k{return no,false}
 r,k:=sourceDomainCovariant[*LocalVarDecl,Node](f.returns);if !k{return no,false}
 first,k:=sourceDomainConcat(a,r);if !k{return no,false}
 p,k:=sourceDomainCovariant[Exp,Node](f.pres);if !k{return no,false}
 next,k:=sourceDomainConcat(first,p);if !k{return no,false}
 q,k:=sourceDomainCovariant[Exp,Node](f.posts);if !k{return no,false}
 result,k:=sourceDomainConcat(next,q);if !k{return no,false}
 // Original independent body.toSeq Some gives fresh singleton List.
 return sourceDomainConcat(result,SourceDomainSeqList(sourcewriterlist.Literal[Node](f.body.Get())))
}
