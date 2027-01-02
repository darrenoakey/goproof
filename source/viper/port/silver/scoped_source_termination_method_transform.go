// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala32–53 actual body transformation.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceMethodCopyBody(m *Method,body *Seqn)(*Method,bool){
 if !sourcePureFunctionNodeOwned(body){return nil,false}
 // Actual copy default primary fields before explicit Option body
 // and independent original Pos, Info, ErrT.
 name:=m.Name()
 fields,k:=sourceProgramMethodCallFields(m);if !k{return nil,false}
 contracts,k:=sourceTerminationMethodContractsOf(m);if !k{return nil,false}
 option:=sourceoption.Some(body)
 if fields.args.list.Known()&&fields.returns.list.Known()&&contracts.pres.list.Known()&&contracts.posts.list.Known(){
   f:=ScopedSourceLibraryMethodFields{Args:fields.args.list,Returns:fields.returns.list,Pres:contracts.pres.list,Posts:contracts.posts.list,Body:option}
   return newSourceParsedMethod(name,f,false,m.Pos(),m.Info(),m.ErrT())
 }
 if fields.args.vector.Known(){
   f:=sourceTerminationMethodFieldsValue{args:fields.args,returns:fields.returns,pres:contracts.pres,posts:contracts.posts,body:option}
   return sourceNewTerminationMethod(name,f,m.Pos(),m.Info(),m.ErrT())
 }
 return nil,false
}
func sourceMethodTransformPositive(b *MethodCheckBase,m *Method,body *Seqn)(*Method,bool){
 o,k:=sourceMethodCheckFields(b);if !k{return nil,false}
 tr,k:=o.self.(*Trafo);if !k{return nil,false}
 owner,k:=sourceTrafoFields(tr);if !k{return nil,false}
 // Actual MContext eager source graph/SCC, only after body Some.
 context,k:=sourceNewMethodContext(b,m,owner.methodGraph);if !k{return nil,false}
 spec,k:=sourceDecreasesSpecificationFromNode(m);if !k{return nil,false}
 nested,k:=sourceNestedContainsPredicateInstances(spec);if !k{return nil,false}
 context.SetNestedRequired(nested)
 stmt,k:=sourceMethodExecuteStrategy(b,context,body);if !k{return nil,false}
 if context.NestedRequired(){stmt,k=sourceNestedAddInformation(&tr.NestedPredicatesBase,stmt);if !k{return nil,false}}
 methodBody,k:=sourceTerminationProofSeqn(sourcewriterlist.Literal(stmt),sourcewriterlist.Nil[Declaration](),NoPosition,NoInfo,NoTrafos);if !k{return nil,false}
 return sourceMethodCopyBody(m,methodBody)
}
