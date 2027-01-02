// Selected source translation of Scala 2.13.18 concurrent.TrieMap
// constructor only. See original Apache-2.0 source/NOTICE; publication held.
package silicon
// Logical nonzero-sized reference owners; physical JVM backing held.
type sourceTrieGeneration struct{identity byte}
type sourceTrieDefaultHashing struct{identity byte}
type sourceTrieMangledHashing struct{identity byte}
type sourceTrieBranchArray struct{values []any}
type sourceTrieCNode struct{prev *sourceTrieCNode;csize,bitmap int32;array *sourceTrieBranchArray;gen *sourceTrieGeneration}
type sourceTrieINode struct{mainnode *sourceTrieCNode;gen *sourceTrieGeneration;equiv any}
type sourceVarTrieMap struct{
 self *sourceVarTrieMap
 effects *sourceTrieCtorEffects
 hashing *sourceTrieMangledHashing
 equality any
 rootupdater any
 root *sourceTrieINode
}
type sourceTrieCtorEffects struct{
 self *sourceTrieCtorEffects
 // Mandatory actual managed class/module initialization/access, original
 // Equiv closure and AtomicReferenceFieldUpdater authority. No native
 // map or fabricated physical updater substitutes.
 class func(string)bool
 universalEquiv func()(any,bool)
 sameEquiv func(any,any)(bool,bool)
 writeMain func(*sourceTrieINode,*sourceTrieCNode)bool
 newRootUpdater func()(any,bool)
}
func(w *sourceTrieCtorEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.universalEquiv!=nil&&w.sameEquiv!=nil&&w.writeMain!=nil&&w.newRootUpdater!=nil}
func sourceNewVarTrieMap(w *sourceTrieCtorEffects)(*sourceVarTrieMap,bool){
 if !w.known(){return nil,false}
 // Original `new TrieMap()` first class access, delegated
 // Hashing.default (fresh Default), then Equiv.universal actual closure.
 if !w.class("scala.collection.concurrent.TrieMap")||!w.class("scala.util.hashing.Hashing$")||!w.class("scala.util.hashing.Hashing$Default"){return nil,false}
 hashf:=&sourceTrieDefaultHashing{}
 if !w.class("scala.math.Equiv$"){return nil,false}
 equiv,k:=w.universalEquiv();if !k||equiv==nil{return nil,false}
 // Original INode.newRootNode: Gen, new CNode(0,new Array(0),gen),
 // then new INode; inherited MainNode.prev and CNodeBase.csize.
 if !w.class("scala.collection.concurrent.INode$")||!w.class("scala.collection.concurrent.Gen"){return nil,false}
 gen:=&sourceTrieGeneration{}
 if !w.class("scala.collection.concurrent.CNode"){return nil,false}
 array:=&sourceTrieBranchArray{values:make([]any,0)}
 cn:=&sourceTrieCNode{csize:-1,bitmap:0,array:array,gen:gen}
 if !w.class("scala.collection.concurrent.INode"){return nil,false}
 root:=&sourceTrieINode{gen:gen,equiv:equiv}
 // INode constructor calls actual inherited static updater WRITE(bn).
 if !w.writeMain(root,cn){return nil,false};root.mainnode=cn
 updater,k:=w.newRootUpdater();if !k||updater==nil{return nil,false}
 // Primary constructor recognizes actual Hashing.Default and creates
 // independent MangledHashing, then equality, updater and root fields.
 if hashf==nil||!w.class("scala.collection.concurrent.TrieMap$MangledHashing"){return nil,false}
 result:=&sourceVarTrieMap{effects:w,hashing:&sourceTrieMangledHashing{},equality:equiv,rootupdater:updater,root:root};result.self=result
 return result,true
}
func sourceVarTrieMapInitiallyKnown(x *sourceVarTrieMap)bool{
 if x==nil||x.self!=x||!x.effects.known()||x.hashing==nil||x.equality==nil||x.rootupdater==nil||x.root==nil{return false}
 r:=x.root;c:=r.mainnode;same,k:=x.effects.sameEquiv(x.equality,r.equiv);if !k||!same{return false};return r.gen!=nil&&r.equiv!=nil&&c!=nil&&c.prev==nil&&c.csize== -1&&c.bitmap==0&&c.array!=nil&&len(c.array.values)==0&&c.gen==r.gen
}
