// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// FastParser.scala633–637/680 and ParseAst.scala1119/1138–1141 actual
// quantifier trigger repetition source List, vars PDelimited and body.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourceParsedTriggerOwner struct{self *PTrigger;group *sourcePCallGroup;inner *PDelimited[PExp,*PReserved]}
func newSourcePTrigger(g *sourcePCallGroup,pos Pos)*PTrigger{
 x:=NewPTrigger(g,pos);x.sourceTrigger=&sourceParsedTriggerOwner{x,g,g.Inner()}
 if _,known:=sourcePTriggerFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PTrigger constructor"})};return x
}
func sourcePTriggerFields(x *PTrigger)(*sourceParsedTriggerOwner,bool){
 if x==nil||x.Self()!=x||x.sourceTrigger==nil{return nil,false}
 o:=x.sourceTrigger
 if o.self!=x||!sourcePDelimitedRef(o.group,x.exp)||o.group.Inner()!=o.inner{return nil,false}
 _,known:=sourcePDelimitedFields(o.inner);return o,known
}
func sourcePTriggerTerms(x *PTrigger)(sourcewriterlist.List[PExp],bool){
 var no sourcewriterlist.List[PExp]
 o,known:=sourcePTriggerFields(x);if !known{return no,false}
 return sourcePDelimitedToSeq(o.group.Inner())
}
type sourceParsedQuantifierOwner struct{
 self PQuantifier
 keyword *PReserved
 vars *PDelimited[*PLogicalVarDecl,*PReserved]
 colon *PReserved
 triggers sourcewriterlist.List[*PTrigger]
 body PExp
 permTrigger *PPermTrigger
 permGroup *PGrouped[PResourceAccess]
 permResource PResourceAccess
}
func sourcePQuantifierMarked(x PQuantifier)bool{
 switch q:=x.(type){case *PForall:return q!=nil&&q.sourceQuantifier!=nil;case *PExists:return q!=nil&&q.sourceQuantifier!=nil;case *PForPerm:return q!=nil&&q.sourceQuantifier!=nil}
 return false
}
func sourcePQuantifierFields(x PQuantifier)(*sourceParsedQuantifierOwner,bool){
 if !sourcePQuantifierMarked(x)||x.Self()!=x{return nil,false}
 var o *sourceParsedQuantifierOwner
 var body PExp
 switch q:=x.(type){case *PForall:o=q.sourceQuantifier;body=q.body;case *PExists:o=q.sourceQuantifier;body=q.body;case *PForPerm:o=q.sourceQuantifier;body=q.body}
 if o.self!=x||!sourcePDelimitedRef(o.keyword,x.Keyword())||!sourcePDelimitedRef(o.vars,x.Vars())||!sourcePDelimitedRef(o.colon,x.C())||!sourcePDelimitedRef(o.body,body)||!o.triggers.Known(){return nil,false}
 if _,known:=sourcePDelimitedFields(o.vars);!known{return nil,false}
 if q,ok:=x.(*PForPerm);ok{
    if !o.triggers.IsEmpty()||!sourcePDelimitedRef(o.permTrigger,q.trigger)||!sourcePNodeOwned(o.permTrigger)||
       !sourcePDelimitedRef(o.permGroup,o.permTrigger.AccessRes())||!sourcePNodeOwned(o.permGroup)||
       !sourcePDelimitedRef(o.permResource,o.permGroup.Inner()){return nil,false}
 }else if o.permTrigger!=nil||o.permGroup!=nil||o.permResource!=nil{return nil,false}
 native:=x.Triggers()
 i:=0;known:=true
 o.triggers.Each(func(t *PTrigger){if i>=len(native)||!sourcePDelimitedRef(t,native[i]){known=false}else if _,ok:=sourcePTriggerFields(t);!ok{known=false};i++})
 return o,known&&i==len(native)
}
func sourcePQuantifierVars(x PQuantifier)(sourcewriterlist.List[*PLogicalVarDecl],bool){
 var no sourcewriterlist.List[*PLogicalVarDecl]
 o,known:=sourcePQuantifierFields(x);if !known{return no,false}
 return sourcePDelimitedToSeq(o.vars)
}
func sourceParserQuantifier(b *FastParserBase,name string,forall bool)fastparse.P[func(*PReserved)PosFunc[PExp]]{
 type parts=rt.Tuple4[*PDelimited[*PLogicalVarDecl,*PReserved],*PReserved,sourcewriterlist.List[*PTrigger],PExp]
 return fastparse.Map(fastparse.Def(name,func()fastparse.P[parts]{
    vars:=b.NonEmptyIdnTypeList(PLogicalVarDeclObj.Apply)
    colon:=b.reservedSym(ColonColon)
    triggers:=fastparse.SourceRepListOf(b.Trigger(),fastparse.RepOpts{Min:0,Max:fastparse.MaxRep,Exactly:-1})
    return fpSeq4(vars,colon,triggers,b.Exp())
 }),func(t parts)func(*PReserved)PosFunc[PExp]{
    return func(k *PReserved)PosFunc[PExp]{
        return func(pos Pos)PExp{
            var q PQuantifier
            if forall{
                actual:=NewPForall(k,t.F1,t.F2,t.F3.Values(),t.F4,pos);q=actual
                actual.sourceQuantifier=&sourceParsedQuantifierOwner{self:q,keyword:k,vars:t.F1,colon:t.F2,triggers:t.F3,body:t.F4}
            }else{
                actual:=NewPExists(k,t.F1,t.F2,t.F3.Values(),t.F4,pos);q=actual
                actual.sourceQuantifier=&sourceParsedQuantifierOwner{self:q,keyword:k,vars:t.F1,colon:t.F2,triggers:t.F3,body:t.F4}
            }
            if _,known:=sourcePQuantifierFields(q);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PQuantifier constructor"})}
            return q
        }
    }
 })
}

// Original FastParser.forperm parses vars, bracketed resource,
// colon and body. The placeholder keyword closure constructs the
// PPermTrigger before returning the curried position constructor.
func sourceParserForPerm(b *FastParserBase)fastparse.P[func(*PReserved)PosFunc[PExp]]{
 type parts=rt.Tuple4[*PDelimited[*PLogicalVarDecl,*PReserved],*PGrouped[PResourceAccess],*PReserved,PExp]
 return fastparse.Map(fastparse.Def("forperm",func()fastparse.P[parts]{
    vars:=b.NonEmptyIdnTypeList(PLogicalVarDeclObj.Apply)
    resource:=b.brackets(b.ResAcc())
    colon:=b.reservedSym(ColonColon)
    return fpSeq4(vars,resource,colon,b.Exp())
 }),func(t parts)func(*PReserved)PosFunc[PExp]{
    return func(k *PReserved)PosFunc[PExp]{
        trigger:=NewPPermTrigger(t.F2)
        return func(pos Pos)PExp{
            q:=NewPForPerm(k,t.F1,trigger,t.F3,t.F4,pos)
            // Original eager PForPerm.triggers=Seq(), canonical Nil.
            q.sourceQuantifier=&sourceParsedQuantifierOwner{self:q,keyword:k,vars:t.F1,colon:t.F3,triggers:sourcewriterlist.Nil[*PTrigger](),body:t.F4,permTrigger:trigger,permGroup:t.F2,permResource:t.F2.Inner()}
            if _,known:=sourcePQuantifierFields(q);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PForPerm constructor"})}
            return q
        }
    }
 })
}
