// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original DecreasesCheck.scala41–55 actual condition check.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceTerminationReasonMeta func(Exp,Position,Info,*ReTrafo)(Exp,bool)
type sourceTerminationMeta3 struct{pos Position;info Info;trafo ErrorTrafo}
func sourceTerminationExpMeta(e Exp)(*sourceTerminationMeta3,bool){
 if !sourcePureFunctionNodeOwned(e){return nil,false}
 raw:=e.GetMetadata();if len(raw)!=3{return nil,false}
 // Original Exp.getMetadata Seq(pos,info,errT) actual strict List,
 // then independent meta indexed demands; raw is compatibility view.
 metadata:=sourcewriterlist.Literal[any](raw[0],raw[1],raw[2])
 p,k:=sourcewriterlist.At(metadata,0);if !k{return nil,false};pos,k:=p.(Position);if !k{return nil,false}
 i,k:=sourcewriterlist.At(metadata,1);if !k{return nil,false};info,k:=i.(Info);if !k{return nil,false}
 t,k:=sourcewriterlist.At(metadata,2);if !k{return nil,false};trafo,k:=t.(ErrorTrafo);if !k{return nil,false}
 return &sourceTerminationMeta3{pos,info,trafo},true
}
func sourceTerminationCreateConditionCheck(required,given sourceoption.Option[Exp],errT *ErrTrafo,reT *ReTrafo,withMeta sourceTerminationReasonMeta)(Stmt,bool){
 if !required.Known()||!given.Known()||withMeta==nil{return nil,false}
 if _,k:=sourceErrTrafoFields(errT);!k{return nil,false};if _,k:=sourceReTrafoFields(reT);!k{return nil,false}
 // Original independent lazy getOrElse defaults: each absent value
 // constructs its own fresh TrueLit with source reason Trafo.
 var r,g Exp
 if required.IsEmpty(){r=NewTrueLit(NoPosition,NoInfo,reT)}else{r=required.Get()}
 if given.IsEmpty(){g=NewTrueLit(NoPosition,NoInfo,reT)}else{g=given.Get()}
 if !sourcePureFunctionNodeOwned(r)||!sourcePureFunctionNodeOwned(g){return nil,false}
 pair:=&struct{r,g Exp}{r,g}
 if _,k:=pair.g.(*TrueLit);k{return actualSourceParsedEmptyStmt(),true}
 if _,k:=pair.r.(*TrueLit);k{
   meta,k:=sourceTerminationExpMeta(pair.g);if !k{return nil,false}
   v,k:=withMeta(pair.g,meta.pos,meta.info,reT);if !k{return nil,false}
   return NewAssert(v,NoPosition,NoInfo,errT),true
 }
 not:=NewNot(pair.r,NoPosition,NoInfo,reT)
 or:=NewOr(not,pair.g,NoPosition,NoInfo,reT)
 return NewAssert(or,NoPosition,NoInfo,errT),true
}
