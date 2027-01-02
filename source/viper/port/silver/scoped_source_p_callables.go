// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ParseAst.scala1588–1603 and actual Function/Predicate/Method parser
// selected source formal args, spec wrappers, returns and body Options.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourceParsedArgGroup = PGrouped[*PDelimited[*PFormalArgDecl,*PReserved]]
type sourceParsedArgOwner struct{
 group *sourceParsedArgGroup
 inner *PDelimited[*PFormalArgDecl,*PReserved]
}
func sourceParsedArgFields(o sourceParsedArgOwner,g *sourceParsedArgGroup)bool{
 if !sourcePDelimitedRef(o.group,g)||o.group.Inner()!=o.inner{return false}
 _,known:=sourcePDelimitedFields(o.inner);return known
}
func sourceParsedFormalArgs(o sourceParsedArgOwner)(sourcewriterlist.List[*PFormalArgDecl],bool){
 var no sourcewriterlist.List[*PFormalArgDecl]
 if !sourceParsedArgFields(o,o.group){return no,false};return sourcePDelimitedToSeq(o.group.Inner())
}
type sourcePFunctionOwner struct{
 self *PFunction
 args sourceParsedArgOwner
 pres,posts *PSpecs
 body sourceoption.Option[*PBracedExp]
}
type sourcePPredicateOwner struct{
 self *PPredicate
 args sourceParsedArgOwner
 body sourceoption.Option[*PBracedExp]
}
type sourcePMethodOwner struct{
 self *PMethod
 args sourceParsedArgOwner
 returns sourceoption.Option[*PMethodReturns]
 returnInner *PDelimited[*PFormalReturnDecl,*PReserved]
 pres,posts *PSpecs
 body sourceoption.Option[*PSeqn]
}
func sourceParsedSpecsFields(p,q *PSpecs)bool{
 if !sourcePDelimitedRef(p,q){return false};_,known:=sourcePSpecsFields(p);return known
}
func sourcePFunctionFields(x *PFunction)(*sourcePFunctionOwner,bool){
 if x==nil||x.Self()!=x||x.sourceFunction==nil{return nil,false}
 o:=x.sourceFunction
 return o,o.self==x&&sourceParsedArgFields(o.args,x.args)&&sourceParsedSpecsFields(o.pres,x.pres)&&sourceParsedSpecsFields(o.posts,x.posts)&&sourcePDelimitedOptionMatches(x.body,o.body)
}
func sourcePPredicateFields(x *PPredicate)(*sourcePPredicateOwner,bool){
 if x==nil||x.Self()!=x||x.sourcePredicate==nil{return nil,false}
 o:=x.sourcePredicate
 return o,o.self==x&&sourceParsedArgFields(o.args,x.args)&&sourcePDelimitedOptionMatches(x.body,o.body)
}
func sourcePMethodFields(x *PMethod)(*sourcePMethodOwner,bool){
 if x==nil||x.Self()!=x||x.sourceMethod==nil{return nil,false}
 o:=x.sourceMethod
 if o.self!=x||!sourceParsedArgFields(o.args,x.args)||!sourceParsedSpecsFields(o.pres,x.pres)||!sourceParsedSpecsFields(o.posts,x.posts)||!sourcePDelimitedOptionMatches(x.returns,o.returns)||!sourcePDelimitedOptionMatches(x.body,o.body){return nil,false}
 if o.returns.IsDefined(){if o.returns.Get().FormalReturns().Inner()!=o.returnInner{return nil,false};if _,known:=sourcePDelimitedFields(o.returnInner);!known{return nil,false}}else if o.returnInner!=nil{return nil,false}
 return o,true
}
func sourcePMethodReturns(x *PMethod)(sourcewriterlist.List[*PFormalReturnDecl],bool){
 var no sourcewriterlist.List[*PFormalReturnDecl];o,known:=sourcePMethodFields(x);if !known{return no,false}
 mapped:=sourceoption.None[sourcewriterlist.List[*PFormalReturnDecl]]()
 if o.returns.IsDefined(){v,known:=sourcePDelimitedToSeq(o.returns.Get().FormalReturns().Inner());if !known{return no,false};mapped=sourceoption.Some(v)}
 if mapped.IsEmpty(){return sourcewriterlist.Nil[*PFormalReturnDecl](),true};return mapped.Get(),true
}
func sourceParserFunctionDecl(b *FastParserBase)fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PFunction]{
 type sig=rt.Tuple4[*PIdnDef,*sourceParsedArgGroup,*PReserved,PType]
 type parts=rt.Tuple2[rt.Tuple2[rt.Tuple2[sig,*PSpecs],*PSpecs],sourceoption.Option[*PBracedExp]]
 return fastparse.Def("functionDecl",func()fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PFunction]{
    signature:=fpSeq4(b.Idndef(),b.ArgList(b.FormalArg()),b.reservedSym(Colon),b.Typ())
    specs:=fastparse.Seq2NW(fastparse.Seq2NW(signature,b.Specifications(b.Precondition())),b.Specifications(b.Postcondition()))
    return fastparse.Map(fastparse.Seq2NW(specs,fastparse.Map(fastparse.Opt(fpLw(b.BracedExp())),sourceParserOption[*PBracedExp])),fpMember(func(ap *PAnnotationsPosition,k *PReserved,t parts)*PFunction{
        s:=t.F1.F1.F1
        x:=NewPFunction(ap.Annotations(),k,s.F1,s.F2,s.F3,s.F4,t.F1.F1.F2,t.F1.F2,sourcePDelimitedProjection(t.F2),ap.Pos())
        sourceBindParsedAnnotations(x,ap)
        x.sourceFunction=&sourcePFunctionOwner{x,sourceParsedArgOwner{s.F2,s.F2.Inner()},t.F1.F1.F2,t.F1.F2,t.F2}
        if _,known:=sourcePFunctionFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Function constructor"})};return x
    }))
 })
}
func sourceParserPredicateDecl(b *FastParserBase)fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PPredicate]{
 type parts=rt.Tuple2[rt.Tuple2[*PIdnDef,*sourceParsedArgGroup],sourceoption.Option[*PBracedExp]]
 return fastparse.Map(fastparse.Def("predicateDecl",func()fastparse.P[parts]{
    return fastparse.Seq2NW(fastparse.Seq2(b.Idndef(),b.ArgList(b.FormalArg())),fastparse.Map(fastparse.Opt(fpLw(b.BracedExp())),sourceParserOption[*PBracedExp]))
 }),fpMember(func(ap *PAnnotationsPosition,k *PReserved,t parts)*PPredicate{
    x:=NewPPredicate(ap.Annotations(),k,t.F1.F1,t.F1.F2,sourcePDelimitedProjection(t.F2),ap.Pos())
    sourceBindParsedAnnotations(x,ap)
    x.sourcePredicate=&sourcePPredicateOwner{x,sourceParsedArgOwner{t.F1.F2,t.F1.F2.Inner()},t.F2}
    if _,known:=sourcePPredicateFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate constructor"})};return x
 }))
}
func sourceParserMethodDecl(b *FastParserBase)fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PMethod]{
 type sig=rt.Tuple2[rt.Tuple2[*PIdnDef,*sourceParsedArgGroup],sourceoption.Option[*PMethodReturns]]
 type parts=rt.Tuple2[rt.Tuple2[rt.Tuple2[sig,*PSpecs],*PSpecs],sourceoption.Option[*PSeqn]]
 return fastparse.Def("methodDecl",func()fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PMethod]{
    signature:=fastparse.Seq2NW(fastparse.Seq2(b.Idndef(),b.ArgList(b.FormalArg())),fastparse.Map(fastparse.Opt(fpLw(b.MethodReturns())),sourceParserOption[*PMethodReturns]))
    specs:=fastparse.Seq2NW(fastparse.Seq2NW(signature,b.Specifications(b.Precondition())),b.Specifications(b.Postcondition()))
    return fastparse.Map(fastparse.Seq2NW(specs,fastparse.Map(fastparse.Opt(fpLw(b.StmtBlock(true))),sourceParserOption[*PSeqn])),fpMember(func(ap *PAnnotationsPosition,k *PReserved,t parts)*PMethod{
        s:=t.F1.F1.F1
        x:=NewPMethod(ap.Annotations(),k,s.F1.F1,s.F1.F2,sourcePDelimitedProjection(s.F2),t.F1.F1.F2,t.F1.F2,sourcePDelimitedProjection(t.F2),ap.Pos())
        sourceBindParsedAnnotations(x,ap)
        o:=&sourcePMethodOwner{self:x,args:sourceParsedArgOwner{s.F1.F2,s.F1.F2.Inner()},returns:s.F2,pres:t.F1.F1.F2,posts:t.F1.F2,body:t.F2}
        if s.F2.IsDefined(){o.returnInner=s.F2.Get().FormalReturns().Inner()}
        x.sourceMethod=o
        if _,known:=sourcePMethodFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method constructor"})};return x
    }))
 })
}
