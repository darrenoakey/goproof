// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original DecreasesCheck.scala144–158 bounded DomainFuncApp actual
// retained ListMap primary map and original List args.
package silver
import("gobra-direct/viper/deps/sourcewriterlist")
type sourceTerminationListMapAppOwner struct{
 self *DomainFuncApp;name,domain string;args sourcewriterlist.List[Exp]
 types *sourceTerminationTypeListMap;typ Type;check sourcewriterlist.List[*ConsistencyError]
}
func sourceTerminationListMapAppMarked(x *DomainFuncApp)bool{return x!=nil&&x.sourceTerminationListMapApp!=nil}
func sourceTerminationListMapAppKnown(x *DomainFuncApp)bool{
 if !sourceTerminationListMapAppMarked(x)||x.Self()!=x||x.sourceDomainApp!=nil||x.sourceDomainAppList1!=nil||x.sourceDomainAppVec1!=nil||x.sourceDomainAppMapN!=nil{return false}
 o:=x.sourceTerminationListMapApp
 return o.self==x&&o.name==x.funcname&&o.domain==x.domainName&&o.typ==x.typ&&o.typ==Bool&&sourceTerminationListMapKnown(o.types)&&o.types.native==x.typVarMap&&sourceProgramListMatches(o.args,x.args)&&sourcewriterlist.Forall(o.args,sourcePureFunctionNodeOwnedExp)
}
func sourceNewTerminationListMapApp(f *DomainFunc,args sourcewriterlist.List[Exp],types *sourceTerminationTypeListMap,pos Position,info Info,errT ErrorTrafo)(*DomainFuncApp,bool){
 if !scopedSourceDomainFuncKnown(f)||!args.Known()||!sourcewriterlist.Forall(args,sourcePureFunctionNodeOwnedExp)||!sourceTerminationListMapKnown(types){return nil,false}
 // Original companion name, retained args/map, then result type
 // substitute(Map) in second list. Actual selected Bool atomic
 // Type.substitute returns receiver without inspecting the Map.
 name:=f.Name()
 typ:=f.Typ();if typ!=Bool{return nil,false}
 domain:=f.DomainName()
 return sourceConstructTerminationListMapApp(name,args,types,pos,info,typ,domain,errT)
}
func sourceConstructTerminationListMapApp(name string,args sourcewriterlist.List[Exp],types *sourceTerminationTypeListMap,pos Position,info Info,typ Type,domain string,errT ErrorTrafo)(*DomainFuncApp,bool){
 if typ!=Bool||!args.Known()||!sourcewriterlist.Forall(args,sourcePureFunctionNodeOwnedExp)||!sourceTerminationListMapKnown(types){return nil,false}
 x:=NewDomainFuncApp(name,args.Values(),types.native,pos,info,typ,domain,errT)
 x.sourceTerminationListMapApp=&sourceTerminationListMapAppOwner{self:x,name:name,domain:domain,args:args,types:types,typ:typ}
 return x,sourceTerminationListMapAppKnown(x)
}
func sourceTerminationListMapAppCheck(x *DomainFuncApp)[]*ConsistencyError{
 if !sourceTerminationListMapAppKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source bounded DomainFuncApp Check"})}
 o:=x.sourceTerminationListMapApp
 v,k:=x.check.GetQualified(func()([]*ConsistencyError,bool){r,k:=sourceApplicationPureList(o.args);if !k{return nil,false};o.check=r;return r.Values(),true},func(raw []*ConsistencyError)bool{return sourceProgramListMatches(o.check,raw)})
 if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source bounded DomainFuncApp Check cache"})};return v
}
type sourceTerminationListMapValuesView struct{root *sourceTerminationListMapNode}
func sourceTerminationListMapAppNodes(x *DomainFuncApp)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node];if !sourceTerminationListMapAppKnown(x){return no,false}
 o:=x.sourceTerminationListMapApp
 args,k:=sourcewriterlist.CovariantView[Exp,Node](o.args);if !k{return no,false}
 // Original ListMap.keys direct reverse-node cons of keys.
 keys:=sourcewriterlist.Nil[Node]()
 for cur:=o.types.root;cur!=sourceTerminationEmptyListMap;cur=cur.init{if !sourceTerminationListMapNodeKnown(cur){return no,false};keys=sourcewriterlist.Cons[Node](cur.key,keys)}
 first:=sourcewriterlist.Concat(args,keys)
 values:=&sourceTerminationListMapValuesView{o.types.root}
 rest:=first
 var pairs sourcewriterlist.List[*ScopedSourceTypeBinding]
 // Original List ++ values Iterable traverses retained left first,
 // then independently demands values view's ListMap tuple iterator.
 combined,k:=sourcewriterlist.FromIteratorQualified(func()(Node,bool,bool){
   if !rest.IsEmpty(){v:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest);return v,true,true}
   if !pairs.Known(){var known bool;pairs,known=sourceTerminationListMapIter(values.root);if !known{return nil,false,false}}
   if pairs.IsEmpty(){return nil,false,true}
   pair:=sourcewriterlist.Head(pairs);pairs=sourcewriterlist.DropOne(pairs);return pair.value,true,true
 });if !k{return no,false}
 return sourcewriterlist.Concat(combined,sourcewriterlist.Literal[Node](x.Typ())),true
}

func sourceTerminationListMapAppEqual(a,b *DomainFuncApp,eq func(Exp,Exp)(bool,bool))(bool,bool){
 if !sourceTerminationListMapAppKnown(a)||!sourceTerminationListMapAppKnown(b)||eq==nil{return false,false}
 x,y:=a.sourceTerminationListMapApp,b.sourceTerminationListMapApp
 same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
 same,k=sourcewriterlist.Equal(x.args,y.args,eq);if !k||!same{return same,k}
 return sourceTerminationListMapEqual(x.types,y.types)
}
