// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Functions.scala162–180 original selected simple leaf or EqCmp body, actual
// shallowCollect lifted partial function and two independent Seq().
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type ScopedSourceRecursiveCallPair struct{Call *FuncApp;Unfoldings sourcewriterlist.List[*Unfolding]}
func ScopedSourceRecursiveCallsSimple(f *Function,module,seqModule,seqVarargs func()bool)(sourcewriterlist.List[*ScopedSourceRecursiveCallPair],bool){
 var no sourcewriterlist.List[*ScopedSourceRecursiveCallPair]
 if f==nil||module==nil||seqModule==nil||seqVarargs==nil||!module()||!seqModule()||!seqVarargs(){return no,false}
 // Original mutable result initialized by Seq(), body.foreach actual
 // Option before the independent per-body Seq() argument.
 result:=sourcewriterlist.Nil[*ScopedSourceRecursiveCallPair]()
 body,k:=ScopedSourceSiliconFunctionBody(f);if !k||!body.Known(){return no,false}
 if body.IsEmpty(){return result,true}
 exp:=body.Get()
 if cmp,k:=exp.(*EqCmp);k{if !ScopedSourceSiliconLocalEqCmpKnown(cmp){return no,false}}else{
  if !ScopedSourceSiliconTranslationLeafKnown(exp){return no,false}
  switch exp.(type){case *TrueLit,*FalseLit,*LocalVar:default:return no,false}
 }
 if !seqModule()||!seqVarargs(){return no,false}
 ufs:=sourcewriterlist.Nil[*Unfolding]();if !ufs.Known(){return no,false}
 // Original e.shallowCollect with lifted match (Let, Unfolding, FuncApp).
 // Selected actual concrete leaf/EqCmp cannot match any; actual traversal still
 // opens original singleton root and complete retained children.
 collected,k:=sourceDomainShallowCollect(exp,func(n Node)(sourceoption.Option[struct{}],bool){
  switch x:=n.(type){
  case *EqCmp:if ScopedSourceSiliconLocalEqCmpKnown(x){return sourceoption.None[struct{}](),true}
  case *TrueLit,*FalseLit,*LocalVar:return sourceoption.None[struct{}](),true
  }
  return sourceoption.Option[struct{}]{},false
 });if !k||!collected.IsEmpty(){return no,false}
 return result,true
}
