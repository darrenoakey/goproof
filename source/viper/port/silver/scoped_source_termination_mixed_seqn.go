// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Statement.scala154–160 Seqn and ExpTransformer.scala138–171.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTerminationSeqnFieldsValue struct{statements SourceDomainSeq[Stmt];declarations SourceDomainSeq[Declaration]}
type sourceTerminationSeqnOwner struct{self *Seqn;fields sourceTerminationSeqnFieldsValue;scope SourceDomainSeq[Declaration]}
func sourceTerminationSeqnInputs(f sourceTerminationSeqnFieldsValue)bool{
 if !f.statements.known()||!f.declarations.known()||(f.statements.list.Known()&&f.declarations.list.Known()){return false}
 // Selected actual mixed/Vector fields, all declaration values actual
 // LocalVarDecl. No generated/native projection promotion.
 return sourceLibrarySeqForall(f.statements,func(s Stmt)bool{return sourcePureFunctionNodeOwned(s)})&&sourceLibrarySeqForall(f.declarations,func(d Declaration)bool{v,k:=d.(*LocalVarDecl);return k&&sourcePureFunctionNodeOwned(v)})
}
func sourceNewTerminationSeqn(f sourceTerminationSeqnFieldsValue,pos Position,info Info,errT ErrorTrafo)(*Seqn,bool){
 if !sourceTerminationSeqnInputs(f){return nil,false}
 x:=NewSeqn(f.statements.values(),f.declarations.values(),pos,info,errT)
 x.sourceTerminationSeqn=&sourceTerminationSeqnOwner{self:x,fields:f}
 _,k:=sourceTerminationSeqnFields(x);return x,k
}
func sourceTerminationSeqnFields(x *Seqn)(*sourceTerminationSeqnOwner,bool){
 if x==nil||x.Self()!=x||x.sourceTerminationSeqn==nil||x.sourceParsedSeqn!=nil||x.sourceOutlineVectors!=nil||x.sourceDefaultMethodSeqn!=nil||x.sourceMethodBackAssignments!=nil||x.sourceOutlineGeneratedLower!=nil{return nil,false}
 o:=x.sourceTerminationSeqn
 return o,o.self==x&&sourceTerminationSeqnInputs(o.fields)&&o.fields.statements.matches(x.ss)&&o.fields.declarations.matches(x.scopedSeqnDeclarations)
}
func sourceTerminationSeqnProjection(x *Seqn)([]any,bool){
 if _,k:=sourceTerminationSeqnFields(x);!k{return nil,false}
 return []any{x.ss,x.scopedSeqnDeclarations},true
}
func sourceTerminationMixedSeqnScope(x *Seqn)(SourceDomainSeq[Declaration],bool){
 var no SourceDomainSeq[Declaration]
 o,k:=sourceTerminationSeqnFields(x);if !k{return no,false}
 _,k=x.scopedDecls.GetQualified(func()([]Declaration,bool){
    f:=o.fields
    // Actual left scopedSeqnDeclarations then complete ss.flatMap,
    // each selected ExtensionStmt's independent declaration list.
    left:=f.declarations
    var extension SourceDomainSeq[Declaration]
    if f.statements.list.Known(){
       v,k:=sourcewriterlist.FlatMapSeq(f.statements.list,sourceParsedSeqnExtensionDeclarations);if !k{return nil,false};extension=SourceDomainSeqList(v)
    }else{
       var values []Declaration
       for i:=0;i<f.statements.vector.Len();i++{
          r,v,k:=sourceParsedSeqnExtensionDeclarations(f.statements.vector.At(i));if !k{return nil,false}
          if r.Known(){r.Each(func(d Declaration){values=append(values,d)})}else if v.Known(){for j:=0;j<v.Len();j++{values=append(values,v.At(j))}}else{return nil,false}
       }
       v,k:=sourcewritervec.BuildFrom(f.statements.vector,values);if !k{return nil,false};extension=SourceDomainSeqVector(v)
    }
    result,k:=sourceDomainConcat(left,extension);if !k{return nil,false}
    o.scope=result;return result.values(),true
 },func(v []Declaration)bool{return o.scope.matches(v)})
 if !k{return no,false};return o.scope,true
}
func sourceTerminationProofSeqnFamilies(stmts SourceDomainSeq[Stmt],decls SourceDomainSeq[Declaration],pos Position,info Info,errT ErrorTrafo)(*Seqn,bool){
 if stmts.list.Known()&&decls.list.Known(){return sourceTerminationProofSeqn(stmts.list,decls.list,pos,info,errT)}
 return sourceNewTerminationSeqn(sourceTerminationSeqnFieldsValue{stmts,decls},pos,info,errT)
}
