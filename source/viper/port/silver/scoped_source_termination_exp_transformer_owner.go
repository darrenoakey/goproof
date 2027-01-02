// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala204–222 eager independent PF objects.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceTerminationExpressionContext interface{ExpressionContext;sourceConditionInEx()(sourceoption.Option[*LocalVarDecl],bool)}
type sourceExpPurePair struct{node Node;context sourceTerminationExpressionContext}
type sourceExpPureRewritePF struct{owner *sourceExpTransformerOwner}
type sourceExpPureRecursionPF struct{owner *sourceExpTransformerOwner}
type sourceExpTransformerOwner struct{self ExpTransformer;base *ExpTransformerBase;rewrite *sourceExpPureRewritePF;recurse *sourceExpPureRecursionPF}
func sourceInitExpTransformer(b *ExpTransformerBase,self ExpTransformer)bool{
 if b==nil||self==nil||b.sourceExpTransformer!=nil||b.expTransformerSelf!=nil{return false}
 t,ok:=self.(*Trafo);if !ok||&t.ExpTransformerBase!=b{return false}
 if _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);!k{return false}
 b.expTransformerSelf=self
 o:=&sourceExpTransformerOwner{self:self,base:b}
 // Original trait two eager PF allocations in order, no callback
 // or context/body construction at this constructor demand.
 o.rewrite=&sourceExpPureRewritePF{o}
 o.recurse=&sourceExpPureRecursionPF{o}
 b.sourceExpTransformer=o
 return true
}
func sourceExpTransformerFields(b *ExpTransformerBase)(*sourceExpTransformerOwner,bool){
 if b==nil||b.sourceExpTransformer==nil{return nil,false}
 o:=b.sourceExpTransformer;t,ok:=o.self.(*Trafo)
 if !ok||&t.ExpTransformerBase!=b||o.base!=b||b.expTransformerSelf!=o.self||o.rewrite==nil||o.rewrite.owner!=o||o.recurse==nil||o.recurse.owner!=o{return nil,false}
 _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);return o,k
}
func(p *sourceExpPureRewritePF)defined(input *sourceExpPurePair)(bool,bool){
 if p==nil||p.owner==nil||input==nil||!sourcePureFunctionNodeOwned(input.node)||input.context==nil{return false,false}
 switch input.node.(type){case *InhaleExhaleExp,AccessPredicate,*MagicWand:return true,true};return false,true
}
func(p *sourceExpPureRewritePF)apply(input *sourceExpPurePair)(*sourceExpPurePair,bool){
 if p==nil||p.owner==nil||input==nil||!sourcePureFunctionNodeOwned(input.node)||input.context==nil{return nil,false}
 var result Node
 switch x:=input.node.(type){
 case *InhaleExhaleExp:
   condition,k:=input.context.sourceConditionInEx();if !k||!condition.Known(){return nil,false}
   if condition.IsDefined(){
      local:=condition.Get().LocalVar()
      result=NewCondExp(local,x.In(),x.Ex(),x.Pos(),NoInfo,NoTrafos)
   }else{result=NewOr(x.In(),x.Ex(),x.Pos(),NoInfo,NoTrafos)}
 case AccessPredicate,*MagicWand:result=NewTrueLit(NoPosition,NoInfo,NoTrafos)
 default:return nil,false
 }
 return &sourceExpPurePair{result,input.context},true
}
func(p *sourceExpPureRecursionPF)lift(n Node)(sourceoption.Option[sourcewriterlist.List[Node]],bool){
 no:=sourceoption.None[sourcewriterlist.List[Node]]()
 if p==nil||p.owner==nil||!sourcePureFunctionNodeOwned(n){return no,false}
 switch x:=n.(type){
 case *Unfolding:return sourceoption.Some(sourcewriterlist.Literal[Node](x.Body())),true
 case AccessPredicate,*MagicWand:return sourceoption.Some(sourcewriterlist.Nil[Node]()),true
 case *Applying:return sourceoption.Some(sourcewriterlist.Literal[Node](x.Body())),true
 case *Forall:return sourceoption.Some(sourcewriterlist.Literal[Node](x.Exp())),true
 default:return no,true
 }
}
