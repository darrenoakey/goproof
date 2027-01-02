// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala1025–1055 original nonsimplified retained List And
// selected constructor/factory and actual Seq equality member.
package silicon
import("strings";"gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceAndMembers struct{terms sourcewriterlist.List[Term]}
type sourceAndOwner struct{self *And;members *sourceAndMembers;sort Sort;stringKnown bool}
func sourceAndKnown(x *And)bool{
 if x==nil||x.Self()!=x||x.sourceAnd==nil{return false};o:=x.sourceAnd
 if o.self!=x||o.members==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||o.sort!=Bool||!sourceAtomicSortKnown(o.sort)||!o.members.terms.Known()||o.members.terms.Len()<2||len(x.ts)!=o.members.terms.Len(){return false}
 i:=0;return sourcewriterlist.Forall(o.members.terms,func(t Term)bool{ok:=t!=x&&sourceSelectedTermKnown(t)&&x.ts[i]==t;i++;return ok})
}
func(x *And)requireSourceAnd(){if !sourceAndKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source And"})}}
func sourceAndCreateList(terms sourcewriterlist.List[Term],w *sourceAndListEffects)(Term,bool){
 if !w.known()||!terms.Known()||terms.Len()<2||w.assertPredef==nil{return nil,false}
 fly,k:=w.authority.terms.factories.useFlyweight();if !k||fly{return nil,false}
 x:=&And{ts:terms.Values()};x.InitSelf(x)
 // Original BooleanTerm eager Bool before case body assertion and
 // equalityDefiningMembers direct retained Seq (technical wrapper).
 sort,k:=sourceAtomicSort("Bool",w.bools.sorts);if !k||!w.assertPredef()||terms.IsEmpty(){return nil,false}
 members:=&sourceAndMembers{terms:terms};x.initCF(x,members)
 x.sourceAnd=&sourceAndOwner{self:x,members:members,sort:sort}
 return x,sourceAndKnown(x)
}
func sourceAndString(x *And)(string,bool){
 if !sourceAndKnown(x){return "",false};o:=x.sourceAnd
 return x.toString.GetQualified(func()(string,bool){
  // Original mkString separator with actual retained List iterator.
  it,k:=sourcewriterlist.NewSourceListIterator(o.members.terms);if !k{return "",false}
  var b strings.Builder
  more,k:=it.HasNext();if !k{return "",false};if !more{o.stringKnown=true;return "",true}
  first,k:=it.Next();if !k{return "",false};v,k:=sourceSelectedTermString(first);if !k{return "",false};b.WriteString(v)
  for{more,k:=it.HasNext();if !k{return "",false};if !more{break};b.WriteString(" && ");t,k:=it.Next();if !k{return "",false};v,k:=sourceSelectedTermString(t);if !k{return "",false};b.WriteString(v)}
  o.stringKnown=true;return b.String(),true
 },func(string)bool{return o.stringKnown})
}
