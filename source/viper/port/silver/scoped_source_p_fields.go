// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala1716–1717 and FastParser.FieldDecl
// selected parsed fields Delimited and optional semicolon.
package silver
import(
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePFieldsOwner struct{
 self *PFields
 fields *PDelimited[*PFieldDecl,*PReserved]
 semi sourceoption.Option[*PReserved]
}
func sourcePFieldsFields(x *PFields)(sourcewriterlist.List[*PFieldDecl],bool){
 var no sourcewriterlist.List[*PFieldDecl]
 if x==nil||x.Self()!=x||x.sourceFields==nil{return no,false}
 o:=x.sourceFields
 if o.self!=x||!sourcePDelimitedRef(x.fields,o.fields)||!sourcePDelimitedOptionMatches(x.s,o.semi){return no,false}
 return sourcePDelimitedToSeq(o.fields)
}
func sourcePFieldsDeclares(x *PFields)(sourcewriterlist.List[PGlobalDeclaration],bool){
 var no sourcewriterlist.List[PGlobalDeclaration]
 f,known:=sourcePFieldsFields(x);if !known{return no,false}
 return sourcewriterlist.CovariantView[*PFieldDecl,PGlobalDeclaration](f)
}
func sourceParserFieldDecl(b *FastParserBase)fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PFields]{
 type parts=rt.Tuple2[*PDelimited[*PFieldDecl,*PReserved],sourceoption.Option[*PReserved]]
 return fastparse.Def("fieldDecl",func()fastparse.P[func(*PReserved)func(*PAnnotationsPosition)*PFields]{
    return fastparse.Map(fastparse.Seq2NW(b.NonEmptyIdnTypeList(PFieldDeclObj.Apply),fastparse.Map(fastparse.Opt(fpLw(b.reservedSym(Semi))),sourceParserOption[*PReserved])),
    fpMember(func(ap *PAnnotationsPosition,k *PReserved,t parts)*PFields{
        x:=NewPFields(ap.Annotations(),k,t.F1,sourcePDelimitedProjection(t.F2),ap.Pos())
        sourceBindParsedAnnotations(x,ap)
        x.sourceFields=&sourcePFieldsOwner{x,t.F1,t.F2}
        // Original constructor does not demand lazy toSeq; qualify
        // direct source Delimited fields, no source declaration map.
        if _,known:=sourcePDelimitedFields(t.F1);!known||!sourcePDelimitedOptionMatches(x.s,t.F2){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Fields constructor"})}
        return x
    }))
 })
}
