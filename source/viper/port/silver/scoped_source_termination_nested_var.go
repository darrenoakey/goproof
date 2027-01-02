// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala127–153.
package silver
import("strconv";"strings";"gobra-direct/viper/deps/sourcewriterlist")
func sourceNestedUniquePredicateInstanceVar(b *NestedPredicatesBase,p *PredicateAccess)(*LocalVarDecl,bool){
 if !sourcePureFunctionNodeOwned(p){return nil,false}
 name:=p.PredicateName()
 args,k:=sourceProgramPredicateAppArgs(p);if !k{return nil,false}
 h,k:=sourceLibrarySeqHash(args,func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)});if !k{return nil,false}
 // Original signed hashCode.toString.replaceAll("-", "_"); fixed
 // logical replacement, physical Java regex/string owner held.
 predName:=name+"_"+strings.ReplaceAll(strconv.FormatInt(int64(int32(h)),10),"-","_")
 predVarName,k:=sourceNestedUniqueLocalVar(b,predName);if !k{return nil,false}
 infoName:=p.PredicateName()
 infoArgs,k:=sourceProgramPredicateAppArgs(p);if !k{return nil,false}
 // Original args.mkString(",") uses each Exp's actual same lazy
 // toString in receiver order (not generic native rt.Str).
 var out strings.Builder
 first:=true
 k=sourceLibrarySeqForall(infoArgs,func(e Exp)bool{
   if !first{out.WriteByte(',')};first=false
   s,k:=sourceTerminationExpString(e);if !k{return false}
   out.WriteString(s);return true
 });if !k{return nil,false}
 info,k:=sourceNewSimpleInfo(sourcewriterlist.Literal(infoName+"_"+out.String()));if !k{return nil,false}
 typ,k:=sourcePredicateInstanceType();if !k{return nil,false}
 return NewLocalVarDecl(predVarName,typ,NoPosition,info,NoTrafos),true
}
func sourceNestedGeneratePredicateAssign(assLocation *LocalVar,pred *PredicateAccess)(*LocalVarAssign,bool){
 if !sourcePureFunctionNodeOwned(assLocation)||!sourcePureFunctionNodeOwned(pred){return nil,false}
 name:=pred.PredicateName()
 args,k:=sourceProgramPredicateAppArgs(pred);if !k||!args.list.Known(){return nil,false}
 pi,k:=sourceNewPredicateInstance(name,args.list,pred.Pos(),pred.Info(),pred.ErrT());if !k{return nil,false}
 return NewLocalVarAssign(assLocation,pi,pred.Pos(),NoInfo,NoTrafos),true
}
