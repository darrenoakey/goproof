// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// FastParser625–628 and ParseAst1156–1173 selected PLet and
// nested source scope, original fresh declaration and ancestor.
package silver
import("gobra-direct/viper/deps/fastparse";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
type sourcePLetScopeOwner struct{self *PLetNestedScope;body PExp}
type sourcePLetOwner struct{self *PLet;k,eq,in *PReserved;variable *PIdnDef;group *PGrouped[PExp];nested *PLetNestedScope}
func sourcePLetScopeFields(x *PLetNestedScope)(*sourcePLetScopeOwner,bool){
 if !sourcePNodeOwned(x)||x.sourceLetScope==nil{return nil,false}
 o:=x.sourceLetScope;return o,o.self==x&&o.body==x.body&&sourcePNodeOwned(o.body)
}
func sourcePLetFields(x *PLet)(*sourcePLetOwner,bool){
 if !sourcePNodeOwned(x)||x.sourceLet==nil{return nil,false}
 o:=x.sourceLet
 if o.self!=x||o.k!=x.l||o.eq!=x.eq||o.in!=x.in||o.variable!=x.variable||o.group!=x.exp||o.nested!=x.nestedScope||!sourcePNodeOwned(o.k)||!sourcePNodeOwned(o.eq)||!sourcePNodeOwned(o.in)||!sourcePNodeOwned(o.variable)||!sourcePNodeOwned(o.group)||!sourcePNodeOwned(o.group.Inner()){return nil,false}
 if o.k.Rs()!=LetObj||o.eq.Rs()!=EqEq||o.in.Rs()!=In{return nil,false}
 _,known:=sourcePLetScopeFields(o.nested);return o,known
}
func sourceNewPLetScope(body PExp,pos Pos)*PLetNestedScope{
 x:=NewPLetNestedScope(body,pos);x.sourceLetScope=&sourcePLetScopeOwner{x,body}
 if _,k:=sourcePLetScopeFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLetNestedScope"})};return x
}
func sourceNewPLet(k *PReserved,id *PIdnDef,eq *PReserved,group *PGrouped[PExp],in *PReserved,nested *PLetNestedScope,pos Pos)*PLet{
 x:=NewPLet(k,id,eq,group,in,nested,pos);x.sourceLet=&sourcePLetOwner{x,k,eq,in,id,group,nested}
 if _,known:=sourcePLetFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLet"})};return x
}
func sourceParserLet(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[PExp]]{
 return fastparse.Map(fastparse.Def("let",func()fastparse.P[rt.Tuple5[*PIdnDef,*PReserved,*PGrouped[PExp],*PReserved,PExp]]{
    return fpSeq5(b.Idndef(),b.reservedSym(EqEq),b.ParenthesizedExp(),b.reservedKw(In),b.Exp())
 }),func(t rt.Tuple5[*PIdnDef,*PReserved,*PGrouped[PExp],*PReserved,PExp])func(*PReserved)PosFunc[PExp]{
    nested:=sourceNewPLetScope(t.F5,t.F5.Pos())
    return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPLet(k,t.F1,t.F2,t.F3,t.F4,nested,pos)}}
 })
}
func sourcePLetAncestor(x *PLetNestedScope)(sourceoption.Option[*PLet],bool){
 no:=sourceoption.None[*PLet]()
 if _,known:=sourcePLetScopeFields(x);!known{return no,false}
 links,known:=sourcePNodeLinks(x);if !known{return no,false}
 current:=links.parent;active:=make(map[PNode]bool)
 for !current.IsEmpty(){
    if _,ok:=current.Get().(*PLet);ok{break}
    n:=current.Get();if active[n]{return no,false};active[n]=true
    links,known=sourcePNodeLinks(n);if !known{return no,false};current=links.parent
 }
 if current.IsEmpty(){return no,true}
 p,ok:=current.Get().(*PLet);if !ok{return no,false}
 if _,known=sourcePLetFields(p);!known{return no,false}
 return sourceoption.Some(p),true
}
func sourcePLetDecl(x *PLet)*PLogicalVarDecl{
 if _,known:=sourcePLetFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLet.decl"})}
 id:=x.Variable()
 colon:=PReservedObj.Implied(Colon)
 typ:=x.Exp().Inner().Typ()
 if !sourceParserSelectedTypeKnown(typ){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLet.decl type"})}
 return NewPLogicalVarDecl(id,colon,typ,x.Variable().Pos())
}
