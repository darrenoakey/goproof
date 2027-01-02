// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationASTExtension45–111 primary source products and
// Rewritable.withChildren changed metadata constructor.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationMeasureChanged(n DecreasesClause,mapped sourcewriterlist.List[any])(Node,bool){
 if _,k:=sourceDecreasesFields(n);!k||!mapped.Known(){return nil,false}
 switch n.(type){case *DecreasesTuple:if mapped.Len()!=2{return nil,false}
 case *DecreasesWildcard:if mapped.Len()!=1{return nil,false}
 default:return nil,false}
 a,k:=sourceRefuteChangedNodeArgs(n,mapped);if !k||len(a)!=mapped.Len()+3{return nil,false}
 pos,k:=a[mapped.Len()].(Position);if !k{return nil,false}
 info,k:=a[mapped.Len()+1].(Info);if !k{return nil,false}
 err,k:=a[mapped.Len()+2].(ErrorTrafo);if !k{return nil,false}
 switch n.(type){
 case *DecreasesTuple:
   tuple,k:=sourcePIMemberSeq[Exp](a[0]);if !k{return nil,false}
   cond,k:=a[1].(sourceoption.Option[Exp]);if !k{return nil,false}
   return NewScopedSourceDecreasesTuple(tuple,cond,pos,info,err)
 case *DecreasesWildcard:
   cond,k:=a[0].(sourceoption.Option[Exp]);if !k{return nil,false}
   return NewScopedSourceDecreasesWildcard(cond,pos,info,err)
 }
 return nil,false
}
