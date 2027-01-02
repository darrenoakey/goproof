// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Strategy child product and Simplifier.scala245–251.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceMixedSeqnContainsEmpty(x *Seqn)(bool,bool){
 o,k:=sourceTerminationSeqnFields(x);if !k{return false,false}
 // Original first stable identifier pattern compares distinct Seqn vs
 // actual Seq classes, always false in this selected receiver path.
 _=actualSourceParsedEmptyStmt()
 target:=actualSourceParsedEmptyStmt()
 found,known:=false,true
 sourceLibrarySeqForall(o.fields.statements,func(s Stmt)bool{
   same,k:=sourceParsedNodeEqual(s,target);if !k{known=false;return false}
   if same{found=true;return false};return true
 })
 return found,known
}
func sourceSimplifierMixedSeqn(x *Seqn)(Node,bool,bool){
 o,k:=sourceTerminationSeqnFields(x);if !k{return nil,false,false}
 found,k:=sourceMixedSeqnContainsEmpty(x);if !k{return nil,false,false}
 if !found{return nil,false,true}
 f:=o.fields;var ss SourceDomainSeq[Stmt]
 pred:=func(s Stmt)(bool,bool){same,k:=sourceParsedNodeEqual(s,actualSourceParsedEmptyStmt());return !same,k}
 if f.statements.list.Known(){
   v,k:=sourcewriterlist.FilterQualified(f.statements.list,pred);if !k{return nil,false,false};ss=SourceDomainSeqList(v)
 }else{
   // Selected fitting Vector prefix1 (<=32). Original filterNot
   // tests each entry once, builds result only after the bitmap;
   // positive changed output is fresh, empty canonical Vector0.
   v:=f.statements.vector
   if v.Len()>32{return nil,false,false}
   var bitmap uint32
   for i:=0;i<v.Len();i++{keep,k:=pred(v.At(i));if !k{return nil,false,false};if keep{bitmap|=uint32(1)<<uint(i)}}
   var kept []Stmt
   for i:=0;i<v.Len();i++{if bitmap&(uint32(1)<<uint(i))!=0{kept=append(kept,v.At(i))}}
   if len(kept)==v.Len(){ss=f.statements}else{r,k:=sourcewritervec.BuildFrom(v,kept);if !k{return nil,false,false};ss=SourceDomainSeqVector(r)}
 }
 r,k:=sourceNewTerminationSeqn(sourceTerminationSeqnFieldsValue{ss,f.declarations},x.Pos(),x.Info(),x.ErrT())
 return r,k,k
}
func sourceRewriteMixedSeqnChildren(x *Seqn,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Seqn,bool){
 if rewrite==nil||equal==nil{return nil,false}
 o,k:=sourceTerminationSeqnFields(x);if !k{return nil,false};f:=o.fields
 if _,k:=sourceTerminationPrimaryChildren(x);!k{return nil,false}
 ss,k:=sourceLibrarySeqMap(f.statements,func(s Stmt)(Stmt,bool){v,k:=rewrite(s);if !k{return nil,false};r,k:=v.(Stmt);return r,k});if !k{return nil,false}
 ds,k:=sourceLibrarySeqMap(f.declarations,func(d Declaration)(Declaration,bool){
    n,k:=d.(Node);if !k{return nil,false};v,k:=rewrite(n);if !k{return nil,false};r,k:=v.(Declaration);return r,k
 });if !k{return nil,false}
 if _,k:=sourceTerminationPrimaryChildren(x);!k{return nil,false}
 same,k:=sourceTerminationMixedSeqEqual(f.statements,ss,func(a,b Stmt)(bool,bool){return equal(a,b)});if !k{return nil,false}
 if same{same,k=sourceTerminationMixedSeqEqual(f.declarations,ds,func(a,b Declaration)(bool,bool){l,lk:=a.(Node);r,rk:=b.(Node);if !lk||!rk{return false,false};return equal(l,r)});if !k{return nil,false}}
 if same{return x,true}
 a,k:=sourcePISequenceSlot(ss);if !k{return nil,false};b,k:=sourcePISequenceSlot(ds);if !k{return nil,false}
 mapped:=sourcewriterlist.Literal[any](a,b)
 r,k:=sourceRefuteChangedConstructor(x,mapped);if !k{return nil,false};v,k:=r.(*Seqn);return v,k
}
