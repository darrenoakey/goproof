// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Ast.scala469–476 Scope.transitiveScopedDecls and Visitor
// shallowCollect: exact retained source family and original same lazy.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceScopeTransitiveDecls(scope Scope,active map[Node]bool)(SourceDomainSeq[Declaration],bool){
 var no SourceDomainSeq[Declaration]
 n,ok:=scope.(Node);if !ok||!sourcePureFunctionNodeOwned(n)||active==nil||active[n]{return no,false}
 base,ok:=scope.(interface{sourceScopeMixin()*ScopeMixin});if !ok{return no,false}
 m:=base.sourceScopeMixin();if m==nil{return no,false}
 active[n]=true;defer delete(active,n)
 _,known:=m.transitiveScopedDecls.GetQualified(func()([]Declaration,bool){
   // Original left scopedDecls first, then independent shallowCollect.
   left,k:=sourceProgramScopeDeclarations(scope);if !k{return nil,false}
   roots:=sourcewriterlist.Literal[Node](n)
   nested,k:=sourcewriterlist.FlatMapSeq(roots,func(root Node)(sourcewriterlist.List[SourceDomainSeq[Declaration]],sourcewritervec.SourceWriterEffectVector[SourceDomainSeq[Declaration]],bool){
      found,k:=sourceTerminationShallow(root,func(node Node)(sourceoption.Option[SourceDomainSeq[Declaration]],bool){
         none:=sourceoption.None[SourceDomainSeq[Declaration]]()
         sub,ok:=node.(Scope);if !ok{return none,true}
         same,k:=sourceTerminationNodeEqual(node,n,make(map[sourceParsedNodePair]bool));if !k{return none,false}
         if same{return none,true}
         declarations,k:=sourceScopeTransitiveDecls(sub,active);if !k{return none,false}
         return sourceoption.Some(declarations),true
      },make(map[Node]bool))
      return found.list,found.vector,k&&found.known()
   });if !k{return nil,false}
   // Original complete outer shallowCollect before independent flatten.
   flattened,k:=sourcewriterlist.FlatMapSeq(nested,func(v SourceDomainSeq[Declaration])(sourcewriterlist.List[Declaration],sourcewritervec.SourceWriterEffectVector[Declaration],bool){return v.list,v.vector,v.known()})
   if !k{return nil,false}
   result,k:=sourceDomainConcat(left,SourceDomainSeqList(flattened));if !k{return nil,false}
   m.sourceTransitive=result
   return result.values(),true
 },func(raw []Declaration)bool{return m.sourceTransitive.matches(raw)})
 if !known{return no,false};return m.sourceTransitive,true
}
