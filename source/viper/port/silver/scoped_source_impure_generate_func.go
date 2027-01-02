// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ImpureAssumeRewriter.scala159–195 actual original generateFunc.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceAssumeGeneratedPair struct{function *DomainFunc;axiom DomainAxiom}
type sourceAssumeCondPermPair struct{condition,perm *LocalVar}
func sourceAssumeFormalLocals(formal sourcewriterlist.List[*LocalVarDecl])(sourcewriterlist.List[Exp],bool){
 return sourcewriterlist.MapQualified(formal,func(d *LocalVarDecl)(Exp,bool){
    if d==nil||d.Self()!=d{return nil,false}
    return d.LocalVar(),true
 })
}
func(o *ImpureAssumeRewriterT)sourceAssumeGenerateFunc(num int32)(*sourceAssumeGeneratedPair,bool){
 if o==nil{return nil,false}
 name:=fmt.Sprintf("__iar__assume_helper_%d",num)
 conds:=sourcewriterlist.Nil[*LocalVar]()
 perms:=sourcewriterlist.Nil[*LocalVar]()
 cDecls:=sourcewriterlist.Nil[*LocalVarDecl]()
 pDecls:=sourcewriterlist.Literal(NewLocalVarDecl("p_0",Perm,NoPosition,NoInfo,NoTrafos))
 // Actual two separate ranges with independent name/constructor calls.
 for i:=int32(0);i<num;i++{
    cDecls=sourcewriterlist.Cons(NewLocalVarDecl(fmt.Sprintf("c_%d",i+1),Bool,NoPosition,NoInfo,NoTrafos),cDecls)
    if i<num{conds=sourcewriterlist.AppendOne(conds,NewLocalVar(fmt.Sprintf("c_%d",i+1),Bool,NoPosition,NoInfo,NoTrafos))}
 }
 for i:=int32(0);i<num;i++{
    pDecls=sourcewriterlist.Cons(NewLocalVarDecl(fmt.Sprintf("p_%d",i+1),Perm,NoPosition,NoInfo,NoTrafos),pDecls)
    if i<num{perms=sourcewriterlist.AppendOne(perms,NewLocalVar(fmt.Sprintf("p_%d",i+1),Perm,NoPosition,NoInfo,NoTrafos))}
 }
 formal:=sourcewriterlist.Concat(cDecls,pDecls)
 pairs:=sourcewriterlist.ZipWith(conds,perms,func(c,p *LocalVar)*sourceAssumeCondPermPair{return &sourceAssumeCondPermPair{c,p}})
 expressions:=sourcewriterlist.Map(pairs,func(cp *sourceAssumeCondPermPair)Exp{
    return NewCondExp(cp.condition,cp.perm,NewNoPerm(NoPosition,NoInfo,NoTrafos),NoPosition,NoInfo,NoTrafos)
 })
 var body Exp=NewLocalVar("p_0",Perm,NoPosition,NoInfo,NoTrafos)
 expressions.Each(func(c Exp){body=NewPermAdd(body,c,NoPosition,NoInfo,NoTrafos)})
 fun,known:=NewScopedSourceDomainFuncList(name,formal,Perm,false,NoPosition,NoInfo,o.domainName,NoTrafos);if !known{return nil,false}
 // Original Forall first formalArgs then trigger constructor, fresh
 // independent formalArgs.map before EACH DomainFuncApp.
 args,known:=sourceAssumeFormalLocals(formal);if !known{return nil,false}
 types:=ScopedSourceEmptyDomainMapN()
 app,known:=ScopedSourceDomainAppMapNApply(fun,SourceDomainSeqList(args),types,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 trigger,known:=ScopedSourceNewLibraryTrigger(sourcewriterlist.Literal[Exp](app),NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 triggers:=sourcewriterlist.Literal(trigger)
 args,known=sourceAssumeFormalLocals(formal);if !known{return nil,false}
 types=ScopedSourceEmptyDomainMapN()
 app,known=ScopedSourceDomainAppMapNApply(fun,SourceDomainSeqList(args),types,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 eq:=NewEqCmp(app,body,NoPosition,NoInfo,NoTrafos)
 axiom,known:=ScopedSourceNewLibraryForall(formal,triggers,eq,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 dax:=NewNamedDomainAxiom(name+"_axiom",axiom,NoPosition,NoInfo,o.domainName,NoTrafos)
 return &sourceAssumeGeneratedPair{fun,dax},true
}
