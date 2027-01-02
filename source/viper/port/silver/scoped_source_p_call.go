// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ParseAst.scala930, FastParser.scala760–770 selected actual PCall
// source args group and source type annotation Option/Tuple2.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePCallGroup = PGrouped[*PDelimited[PExp,*PReserved]]
type sourcePCallAnnotation struct{colon *PReserved;typ PType}
type sourcePCallOwner struct{
 self *PCall
 id *PIdnRef
 args *sourcePCallGroup
 inner *PDelimited[PExp,*PReserved]
 annotation sourceoption.Option[*sourcePCallAnnotation]
}
func newSourcePCall(id *PIdnRef,args *sourcePCallGroup,a sourceoption.Option[*sourcePCallAnnotation],pos Pos)*PCall{
 if !a.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall annotation"})}
 native:=rt.None[rt.Tuple2[*PReserved,PType]]()
 if a.IsDefined(){v:=a.Get();if v==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall annotation tuple"})};native=rt.Some(rt.T2[*PReserved,PType](v.colon,v.typ))}
 x:=&PCall{idnref:id,callArgs:args,typeAnnotated:native}
 x.InitPExp(x,pos)
 x.InitPOpApp()
 x.sourceCall=&sourcePCallOwner{x,id,args,args.Inner(),a}
 if !sourceBindParserCallOp(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall operator state"})}
 if _,known:=sourcePCallFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall constructor"})}
 return x
}
func sourcePCallFields(x *PCall)(*sourcePCallOwner,bool){
 if x==nil||x.Self()!=x||x.sourceCall==nil{return nil,false}
 o:=x.sourceCall
 if o.self!=x||!sourcePDelimitedRef(o.id,x.idnref)||!sourcePDelimitedRef(o.args,x.callArgs)||o.args.Inner()!=o.inner||!o.annotation.Known()||o.annotation.IsDefined()!=x.typeAnnotated.IsDefined(){return nil,false}
 if _,known:=sourcePDelimitedFields(o.inner);!known{return nil,false}
 if o.annotation.IsDefined(){
    a:=o.annotation.Get();raw:=x.typeAnnotated.Get()
    if a==nil||!sourcePDelimitedRef(a.colon,raw.F1)||!sourcePDelimitedRef(a.typ,raw.F2){return nil,false}
 }
 return o,true
}
func sourcePCallArgs(x *PCall)(sourcewriterlist.List[PExp],bool){
 var no sourcewriterlist.List[PExp]
 o,known:=sourcePCallFields(x);if !known{return no,false}
 return sourcePDelimitedToSeq(o.args.Inner())
}
func sourceParserFuncApp(b *FastParserBase)fastparse.P[*PCall]{
 type parts=rt.Tuple2[rt.Tuple2[*PIdnRef,sourceoption.Option[Pos]],*sourcePCallGroup]
 return b.pos(fastparse.Map(fastparse.Def("funcApp",func()fastparse.P[parts]{
    id:=b.Idnref[PCallable]()
    blanks:=fastparse.RepOf(fastparse.Lit(" "),fastparse.RepOpts{Min:1,Max:fastparse.MaxRep,Exactly:-1,NoWS:true})
    space:=b.pos(fastparse.Map(blanks,func([]fastparse.Unit)PosFunc[Pos]{return func(pos Pos)Pos{return pos}}))
    optional:=fastparse.Map(fastparse.Opt(space),sourceParserOption[Pos])
    return fastparse.Seq2NW(fastparse.Seq2NW(id,optional),b.ArgList(b.Exp()))
 }),func(t parts)PosFunc[*PCall]{
    // Original optional warning foreach before fresh position closure.
    if t.F1.F2.IsDefined(){b.addWarning("Whitespace between a function identifier and the opening paren is deprecated, remove the spaces",t.F1.F2.Get())}
    return func(pos Pos)*PCall{return newSourcePCall(t.F1.F1,t.F2,sourceoption.None[*sourcePCallAnnotation](),pos)}
 }))
}
func sourceParserTypedFuncApp(b *FastParserBase)fastparse.P[*PCall]{
 type pair=rt.Tuple2[*PReserved,PType]
 first:=b.FuncApp()
 parsed:=fastparse.Map(fpLw(fastparse.Seq2(b.reservedSym(Colon),b.Typ())),func(t pair)*sourcePCallAnnotation{return &sourcePCallAnnotation{t.F1,t.F2}})
 optional:=fastparse.Map(fastparse.Opt(parsed),sourceParserOption[*sourcePCallAnnotation])
 return b.pos(fastparse.Map(fastparse.Seq2NW(first,optional),func(t rt.Tuple2[*PCall,sourceoption.Option[*sourcePCallAnnotation]])PosFunc[*PCall]{
    return func(pos Pos)*PCall{
        if _,known:=sourcePCallFields(t.F1);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source typed PCall copy"})}
        return newSourcePCall(t.F1.CallableIdnref(),t.F1.CallArgs(),t.F2,pos)
    }
 }))
}
