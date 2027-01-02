// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala40–125 selected proof methods.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
type sourceFunctionProofWitness struct{
 graph *sourceFunctionGraphFactory
}
type sourceDecreasesSpecIterator struct{owner *DecreasesSpecification;arity,index int32}
func sourceDecreasesSpecProductIterator(x *DecreasesSpecification)(*sourceDecreasesSpecIterator,bool){
 if _,k:=sourceDecreasesSpecificationFields(x);!k{return nil,false}
 // Original ScalaRunTime.typedProductIterator fresh arity/index only;
 // caller does not consume any of the three Option fields.
 return &sourceDecreasesSpecIterator{owner:x,arity:3},true
}
func sourceFunctionProofContext(b *FunctionCheckBase,f *Function,w *sourceFunctionProofWitness)(*FContext,bool){
 if w==nil||w.graph==nil{return nil,false}
 return sourceNewFunctionContext(b,f,func(b *FunctionCheckBase)(sourcewriterlist.List[scalachamp.Set[*Function]],bool){return sourceFunctionCheckSCCs(b,w.graph)})
}
func sourceFunctionProofReduce(es SourceDomainSeq[Exp])(Exp,bool){
 if !es.known()||es.IsEmpty(){return nil,false}
 var result Exp
 apply:=func(e Exp)bool{if !sourcePureFunctionNodeOwned(e){return false};if result==nil{result=e}else{result=NewAnd(result,e,result.Pos(),NoInfo,NoTrafos)};return true}
 if !sourceLibrarySeqForall(es,apply){return nil,false};return result,true
}
func sourceFunctionProofReplaceResult(e Exp,d *LocalVarDecl)(Exp,bool){
 if d==nil||d.Self()!=d{return nil,false}
 rule:=sourcePermissionTransformRule{
    defined:func(n Node)(bool,bool){_,k:=n.(*Result);return k,true},
    apply:func(n Node)(Node,bool){if _,k:=n.(*Result);!k{return nil,false};v:=d.LocalVar();return v,sourcePureFunctionNodeOwned(v)},
 }
 r,k:=sourcePermissionRootTransform(e,rule,true);if !k{return nil,false};v,k:=r.(Exp);return v,k
}
func sourceFunctionProofSimplified(t *Trafo,e Exp,c *FContext,inhale,requireNested bool,w *sourceFunctionProofWitness)(Stmt,bool){
 stmt,k:=sourceTerminationTransformExpression(t,e,c,inhale);if !k{return nil,false}
 reduced,k:=sourceSimplifySelected(stmt,false);if !k{return nil,false}
 out,k:=reduced.(Stmt);if !k{return nil,false}
 if requireNested{return sourceNestedAddInformation(&t.NestedPredicatesBase,out)}
 return out,true
}
func sourceFunctionProofMethod(f *Function,name string,body Stmt,locals func()(sourcewriterlist.List[Declaration],bool),includePres bool)(sourcewriterlist.List[*Method],bool){
 no:=sourcewriterlist.Nil[*Method]()
 same,k:=sourceTerminationNodeEqual(body,actualSourceParsedEmptyStmt(),make(map[sourceParsedNodePair]bool));if !k{return no,false}
 if same{return no,true}
 // Original Method(name,f.formalArgs,Nil,f.pres/Nil,Nil,Option(...)),
 // selected actual List primary fields. Mixed Vector owner held.
 args,k:=sourceProgramFunctionFormalArgs(f);if !k{return no,false}
 returns:=sourcewriterlist.Nil[*LocalVarDecl]()
 var pres SourceDomainSeq[Exp]
 if includePres{fields,k:=sourceFunctionContractFieldsOf(f);if !k{return no,false};pres=fields.pres}else{pres=SourceDomainSeqList(sourcewriterlist.Nil[Exp]())}
 posts:=sourcewriterlist.Nil[Exp]()
 ss:=sourcewriterlist.Literal(body)
 decls,k:=locals();if !k{return no,false}
 seq,k:=sourceTerminationProofSeqn(ss,decls,NoPosition,NoInfo,NoTrafos);if !k{return no,false}
 option:=sourceoption.Some(seq)
 var method *Method
 if args.list.Known(){
    if !pres.list.Known(){return no,false}
    method,k=newSourceParsedMethod(name,ScopedSourceLibraryMethodFields{Args:args.list,Returns:returns,Pres:pres.list,Posts:posts,Body:option},false,NoPosition,f.Info(),NoTrafos)
 }else{
    method,k=sourceNewTerminationMethod(name,sourceTerminationMethodFieldsValue{args:args,returns:SourceDomainSeqList(returns),pres:pres,posts:SourceDomainSeqList(posts),body:option},NoPosition,f.Info(),NoTrafos)
 }
 if !k{return no,false}
 return sourcewriterlist.Literal(method),true
}
func sourceFunctionProofMethodsPositive(b *FunctionCheckBase,f *Function,respect bool,w *sourceFunctionProofWitness)(sourcewriterlist.List[*Method],bool){
 no:=sourcewriterlist.Nil[*Method]()
 o,k:=sourceFunctionCheckFields(b);if !k||!sourcePureFunctionNodeOwned(f){return no,false}
 t,k:=o.self.(*Trafo);if !k{return no,false}
 spec,k:=sourceFunctionSpecByName(b,f.Name());if !k{return no,false}
 fieldsOp,k:=sourceDecreasesSpecificationFields(spec);if !k{return no,false}
 if fieldsOp.tuple.IsEmpty(){return no,true}
 if !sourceFunctionGraphKeyKnown(f){return no,false}
 // Two independent original fromNode calls, first nested subtype then
 // second unused productIterator creation.
 s,k:=sourceDecreasesSpecificationFromNode(f);if !k{return no,false}
 requireNested,k:=sourceNestedContainsPredicateInstances(s);if !k{return no,false}
 s,k=sourceDecreasesSpecificationFromNode(f);if !k{return no,false}
 if _,k:=sourceDecreasesSpecProductIterator(s);!k{return no,false}
 bodyProof:=no
 fields,k:=sourceFunctionContractFieldsOf(f);if !k{return no,false}
 if fields.body.IsDefined(){
    name,k:=sourceProgramManagerUniqueName(&t.ProgramManagerBase,f.Name()+"_termination_proof");if !k{return no,false}
    context,k:=sourceFunctionProofContext(b,f,w);if !k{return no,false}
    fields,k=sourceFunctionContractFieldsOf(f);if !k{return no,false}
    stmt,k:=sourceFunctionProofSimplified(t,fields.body.Get(),context,false,requireNested,w);if !k{return no,false}
    bodyProof,k=sourceFunctionProofMethod(f,name,stmt,func()(sourcewriterlist.List[Declaration],bool){return sourcewriterlist.Nil[Declaration](),true},true);if !k{return no,false}
 }
 postProof:=no
 fields,k=sourceFunctionContractFieldsOf(f);if !k{return no,false}
 if !fields.posts.IsEmpty(){
    name,k:=sourceProgramManagerUniqueName(&t.ProgramManagerBase,f.Name()+"_posts_termination_proof");if !k{return no,false}
    context,k:=sourceFunctionProofContext(b,f,w);if !k{return no,false}
    resultName,k:=sourceFunctionCheckVariableName(b,false);if !k{return no,false}
    typ:=f.Typ();pos:=f.Result().Pos();info:=f.Result().Info()
    trafo,k:=newSourceNodeTrafo(f.Result());if !k{return no,false}
    resultVariable:=NewLocalVarDecl(resultName,typ,pos,info,trafo)
    fields,k=sourceFunctionContractFieldsOf(f);if !k{return no,false}
    mapped,k:=sourceLibrarySeqMap(fields.posts,func(e Exp)(Exp,bool){return sourceFunctionProofReplaceResult(e,resultVariable)});if !k{return no,false}
    posts,k:=sourceFunctionProofReduce(mapped);if !k{return no,false}
    stmt,k:=sourceFunctionProofSimplified(t,posts,context,false,requireNested,w);if !k{return no,false}
    postProof,k=sourceFunctionProofMethod(f,name,stmt,func()(sourcewriterlist.List[Declaration],bool){
       cond,k:=context.sourceConditionInEx();if !k||!cond.IsDefined(){return sourcewriterlist.List[Declaration]{},false}
       return sourcewriterlist.Literal[Declaration](resultVariable,cond.Get()),true
    },true);if !k{return no,false}
 }
 proof:=sourcewriterlist.Concat(bodyProof,postProof)
 preProof:=no
 fields,k=sourceFunctionContractFieldsOf(f);if !k{return no,false}
 if !fields.pres.IsEmpty(){
    name,k:=sourceProgramManagerUniqueName(&t.ProgramManagerBase,f.Name()+"_pres_termination_proof");if !k{return no,false}
    context,k:=sourceFunctionProofContext(b,f,w);if !k{return no,false}
    fields,k=sourceFunctionContractFieldsOf(f);if !k{return no,false}
    pres,k:=sourceFunctionProofReduce(fields.pres);if !k{return no,false}
    stmt,k:=sourceFunctionProofSimplified(t,pres,context,true,false,w);if !k{return no,false}
    preProof,k=sourceFunctionProofMethod(f,name,stmt,func()(sourcewriterlist.List[Declaration],bool){
       cond,k:=context.sourceConditionInEx();if !k||!cond.IsDefined(){return sourcewriterlist.List[Declaration]{},false}
       return sourcewriterlist.Literal[Declaration](cond.Get()),true
    },false);if !k{return no,false}
 }
 proof=sourcewriterlist.Concat(proof,preProof)
 if respect{return proof,true}
 return sourcewriterlist.MapQualified(proof,sourceTerminationRemovePermissionsMethod)
}

// Technical source owner capability binding; no default graph, JVM
// class/identity inference, private plugin fallback or execution.
func sourceBindTerminationProofWitness(t *Trafo,w *sourceFunctionProofWitness)bool{
 o,k:=sourceTrafoFields(t);if !k||w==nil||w.graph==nil||w.graph.construct==nil||w.graph.present==nil||o.transformed.IsDefined(){return false}
 if o.proof!=nil{return o.proof==w}
 o.proof=w;return true
}
