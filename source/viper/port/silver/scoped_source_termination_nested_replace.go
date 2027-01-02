// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original NestedPredicates.scala55–57; Scala 2.13.18 immutable.ListMap,
// Apache License 2.0, selected logical factory and direct key search.
package silver
type sourceNestedFormalNode struct{empty bool;key *LocalVar;value Exp;init *sourceNestedFormalNode}
var sourceNestedFormalEmpty=&sourceNestedFormalNode{empty:true}
type sourceNestedFormalBuilder struct{aliased bool;underlying *sourceNestedFormalNode}
func sourceNestedFormalKeyKnown(v *LocalVar)bool{return sourcePureFunctionNodeOwned(v)&&SourceLocalVarAdmitted(v)}
func sourceNestedFormalNodeKnown(n *sourceNestedFormalNode)bool{
 return n==sourceNestedFormalEmpty||(n!=nil&&!n.empty&&n.init!=nil&&sourceNestedFormalKeyKnown(n.key)&&sourcePureFunctionNodeOwned(n.value))
}
func(b *sourceNestedFormalBuilder)add(pair *sourceFunctionSubstitutionPair)bool{
 if b==nil||b.aliased||b.underlying==nil||pair==nil||!sourceNestedFormalKeyKnown(pair.key)||!sourcePureFunctionNodeOwned(pair.value){return false}
 // Original ListMapBuilder.insertValueAtKeyReturnFound stored-key
 // receiver, modifies only value, retaining original node and key.
 for cur:=b.underlying;cur!=sourceNestedFormalEmpty;cur=cur.init{
   if !sourceNestedFormalNodeKnown(cur){return false}
   eq,k:=SourceLocalVarEqual(cur.key,pair.key);if !k{return false}
   if eq{cur.value=pair.value;return true}
 }
 b.underlying=&sourceNestedFormalNode{key:pair.key,value:pair.value,init:b.underlying};return true
}
func sourceNestedFormalMap(formals SourceDomainSeq[*LocalVarDecl],args func()(SourceDomainSeq[Exp],bool))(*sourceNestedFormalNode,bool){
 if !formals.known()||args==nil{return nil,false}
 keys,k:=sourceLibrarySeqMap(formals,func(d *LocalVarDecl)(*LocalVar,bool){
   if !sourcePureFunctionNodeOwned(d){return nil,false}
   v:=d.LocalVar();return v,sourceNestedFormalKeyKnown(v)
 });if !k{return nil,false}
 // Actual independent pap.loc.args occurs after complete formal map.
 actual,k:=args();if !k{return nil,false}
 pairs,k:=sourceFunctionArgumentPairs(keys,actual);if !k{return nil,false}
 // Generic ListMap.from Seq, builder even for canonical empty pairs.
 builder:=&sourceNestedFormalBuilder{underlying:sourceNestedFormalEmpty}
 if !sourceLibrarySeqForall(pairs,builder.add){return nil,false}
 builder.aliased=true
 return builder.underlying,true
}
func sourceNestedFormalContains(root *sourceNestedFormalNode,v *LocalVar)(bool,bool){
 if !sourceNestedFormalNodeKnown(root)||!sourceNestedFormalKeyKnown(v){return false,false}
 // Actual ListMap.Node.containsInternal: no intermediate Some.
 for cur:=root;cur!=sourceNestedFormalEmpty;cur=cur.init{
   if !sourceNestedFormalNodeKnown(cur){return false,false}
   eq,k:=SourceLocalVarEqual(v,cur.key);if !k||eq{return eq,k}
 }
 return false,true
}
func sourceNestedFormalApply(root *sourceNestedFormalNode,v *LocalVar)(Exp,bool){
 if !sourceNestedFormalNodeKnown(root)||!sourceNestedFormalKeyKnown(v){return nil,false}
 // Actual ListMap.Node.applyInternal: independent direct search,
 // no intermediate Some. Missing-key exception held.
 for cur:=root;cur!=sourceNestedFormalEmpty;cur=cur.init{
   if !sourceNestedFormalNodeKnown(cur){return nil,false}
   eq,k:=SourceLocalVarEqual(v,cur.key);if !k{return nil,false}
   if eq{return cur.value,true}
 }
 return nil,false
}
func sourceNestedReplaceFormalArguments(e Exp,m *sourceNestedFormalNode)(Exp,bool){
 if !sourcePureFunctionNodeOwned(e)||!sourceNestedFormalNodeKnown(m){return nil,false}
 if m==sourceNestedFormalEmpty{return e,true}
 if !sourcePermissionNodeProductAdmitted(e){return nil,false}
 rule:=sourcePermissionTransformRule{
   defined:func(n Node)(bool,bool){v,k:=n.(*LocalVar);if !k{return false,true};return sourceNestedFormalContains(m,v)},
   apply:func(n Node)(Node,bool){
     v,k:=n.(*LocalVar);if !k{return nil,false}
     yes,k:=sourceNestedFormalContains(m,v);if !k||!yes{return nil,false}
     return sourceNestedFormalApply(m,v)
   },
 }
 r,k:=sourcePermissionRootTransform(e,rule,false);if !k{return nil,false}
 v,k:=r.(Exp);return v,k
}
