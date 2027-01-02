// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original PredicateInstancePASTExtension.scala20–29 and
// PredicateInstancePlugin.scala33–36 actual source constructor/parser.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/rt")
type sourcePPredicateInstanceOwner struct{
 self *PPredicateInstance
 marker *PReserved
 id *PIdnRef
 args *sourcePCallGroup
 typ *PPrimitiv[*PPredicateInstanceKeywordT]
 deque *sourceParserDeque[PTypeSubstitution]
 alias *PCall
}
func sourceNewPPredicateInstance(marker *PReserved,id *PIdnRef,args *sourcePCallGroup,pos Pos)(*PPredicateInstance,bool){
 if !sourcePNodeOwned(marker)||marker.Rs()!=PMarkerSymbol||!sourcePNodeOwned(args){return nil,false}
 if _,known:=sourceIdnUseFields(id);!known{return nil,false}
 if _,known:=sourcePDelimitedFields(args.Inner());!known{return nil,false}
 x:=&PPredicateInstance{m:marker,idnuse:id,args:args}
 x.InitPExp(x,pos)
 // Original fresh PReserved and independent fresh primitive positions
 // before ArrayDeque construction.
 keyword:=NewPReserved(PPredicateInstanceKeyword,rt.T2[Position,Position](NoPosition,NoPosition))
 typ:=NewPPrimitiv[*PPredicateInstanceKeywordT](keyword,rt.T2[Position,Position](NoPosition,NoPosition))
 x.typ=typ
 deque:=sourceNewParserDeque[PTypeSubstitution]()
 x.sourceInstance=&sourcePPredicateInstanceOwner{self:x,marker:marker,id:id,args:args,typ:typ,deque:deque}
 _,known:=sourcePPredicateInstanceFields(x);return x,known
}
func sourcePPredicateInstanceFields(x *PPredicateInstance)(*sourcePPredicateInstanceOwner,bool){
 if !sourcePNodeOwned(x)||x.sourceInstance==nil{return nil,false}
 o:=x.sourceInstance
 if o.self!=x||o.marker!=x.m||!sourcePNodeOwned(o.marker)||o.marker.Rs()!=PMarkerSymbol||o.id!=x.idnuse||o.args!=x.args||!sourcePNodeOwned(o.args)||o.typ!=x.typ||!sourcePNodeOwned(o.typ)||!o.deque.known()||x.typeSubstitutions_!=nil{return nil,false}
 if !sourcePNodeOwned(o.typ.Name())||o.typ.Name().Rs()!=PPredicateInstanceKeyword{return nil,false}
 if _,known:=sourceIdnUseFields(o.id);!known{return nil,false}
 if _,known:=sourcePDelimitedFields(o.args.Inner());!known{return nil,false}
 if _,known:=sourceParserBracketsFields(x);!known{return nil,false}
 if o.alias!=nil{a,known:=sourceParserOpDequeFields(o.alias);if !known||a.deque!=o.deque{return nil,false}}else if o.deque.length()!=0{return nil,false}
 return o,true
}
func sourcePredicateInstanceParser(b *FastParserBase)fastparse.P[*PPredicateInstance]{
 return b.posRule("predicateInstance",func()fastparse.P[PosFunc[*PPredicateInstance]]{
  return fastparse.Map(fastparse.Seq2(b.reservedSym(PMarkerSymbol),b.PredAcc()),func(p rt.Tuple2[*PReserved,*PCall])PosFunc[*PPredicateInstance]{
   call,known:=sourcePCallFields(p.F2);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual predicate instance PCall owner"})}
   // Original first-list captures retype and callArgs before position
   // closure; retype creates fresh typed id with retained decls.
   id:=PIdnRef_Retype[*PPredicate](call.id)
   args:=call.args
   return func(pos Pos)*PPredicateInstance{v,known:=sourceNewPPredicateInstance(p.F1,id,args,pos);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source predicate instance constructor"})};return v}
  })
 })
}
func sourcePredicateInstanceParserCallback(x *PredicateInstancePlugin,ctx *fastparse.Ctx)(PExp,bool,bool){
 o,known:=sourceDefaultPluginFields(x);if !known||ctx==nil{return nil,false,false}
 v,matched:=sourcePredicateInstanceParser(o.fp.Base())(ctx);return v,matched,true
}
