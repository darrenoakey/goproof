// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala117–152 selected well-founded axiom
// shallowCollect guard and independent source substitution demands.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationWellFoundedCall(c *PCall)(bool,bool){
 state,known:=sourceParserCallStateFields(c);if !known{return false,false}
 if state.renaming.IsEmpty(){return false,true}
 // Original repeated idnref.name in the || guard.
 if c.CallableIdnref().Name()!="decreases"&&c.CallableIdnref().Name()!="bounded"{return false,true}
 decl,known:=sourceParserCallFuncDecl(c);if !known{return false,false}
 if decl.IsEmpty(){return false,true}
 f,ok:=decl.Get().(*PDomainFunction);if !ok{return false,true}
 domain,known:=sourceParserAncestorDomain(f);if !known||domain.IsEmpty(){return false,false}
 return domain.Get().Idndef().Name()=="WellFoundedOrder",true
}
func sourceTerminationUnexpectedConstrainedType(t PType,wf sourceoption.Option[string])(bool,bool){
 if !wf.Known(){return false,false}
 valid,known:=sourceParserSubLeafValid(t);if !known||!valid{return false,known}
 if wf.IsEmpty(){return true,true}
 var names sourcewriterlist.List[string]
 if r,known:=sourceResolverPrimitive(t);known{
  if r.Rs()==PermObj{names=sourcewriterlist.Literal("Rational","Perm")}else{names=sourcewriterlist.Literal(r.Rs().(PKeyword).Keyword())}
 }else if _,collection:=sourceParserCollectionClass(t);collection{
  g,ok:=t.(PGenericType);if !ok{return false,false}
  o,known:=sourceParserCollectionFields(g);if !known{return false,false}
  k,ok:=o.keyword.Rs().(PKeyword);if !ok{return false,false}
  names=sourcewriterlist.Literal(k.Keyword())
 }else if d,ok:=t.(*PDomainType);ok{
  if _,known:=sourceParsedDomainTypeFields(d);!known{return false,false}
  if d.Domain().Name()=="PredicateInstance"{names=sourcewriterlist.Literal("PredicateInstances")}else{names=sourcewriterlist.Literal(d.Domain().Name())}
 }else{return false,false} // other PGenericType / MatchError held
 for rest:=names;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
  // Original typeNames.exists(tn => wfTypeName.contains(tn)).
  n:=sourcewriterlist.Head(rest)
  if wf.IsDefined()&&wf.Get()==n{return false,true}
 }
 return true,true
}
func sourceTerminationCallDomainSubGet(c *PCall)(PTypeSubstitution,bool){
 state,known:=sourceParserCallStateFields(c);if !known||state.domainSub.IsEmpty(){return nil,false}
 return state.domainSub.Get(),true
}
func sourceTerminationUnexpectedAxiom(ax *PAxiom,wf sourceoption.Option[string])(sourcewriterlist.List[PType],bool){
 var no sourcewriterlist.List[PType]
 if _,known:=sourcePAxiomFields(ax);!known||!wf.Known(){return no,false}
 return sourcePNodeShallowCollect(ax.Exp(),func(n PNode)(sourceoption.Option[PType],bool){
  no:=sourceoption.None[PType]()
  c,ok:=n.(*PCall);if !ok{return no,true}
  wellFounded,known:=sourceTerminationWellFoundedCall(c);if !known||!wellFounded{return no,known}
  state,known:=sourceParserCallStateFields(c);if !known{return no,false};if state.domainSub.IsEmpty(){return no,true}
  sub,known:=sourceTerminationCallDomainSubGet(c);if !known{return no,false}
  // Original PTypeSubstitution.contains = get.nonEmpty, not direct Map.contains.
  get,known:=sourceParserSubstitutionGet(sub,"T");if !known||get.IsEmpty(){return no,known}
  sub,known=sourceTerminationCallDomainSubGet(c);if !known{return no,false}
  get,known=sourceParserSubstitutionGet(sub,"T");if !known||get.IsEmpty(){return no,false}
  unexpected,known:=sourceTerminationUnexpectedConstrainedType(get.Get(),wf);if !known||!unexpected{return no,known}
  // Original independent final PF application get, not cached guard.
  sub,known=sourceTerminationCallDomainSubGet(c);if !known{return no,false}
  get,known=sourceParserSubstitutionGet(sub,"T");if !known||get.IsEmpty(){return no,false}
  return sourceoption.Some(get.Get()),true
 })
}
