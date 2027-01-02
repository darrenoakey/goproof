// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Translator.scala PIf: condition, then block, independent
// actual continuation Option.map and lazy EmptyStmt fallback.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func(x *Translator)sourceTranslateIf(st *PIf,position func()Position,info Info,attachMeta func(func(Position,Info,ErrorTrafo)Stmt,Position,Info,ErrorTrafo)Stmt)Stmt{
 o,known:=sourcePIfFields(st);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed If owner"})}
 cond,then,optional:=st.cond,st.thn,o.els
 // DependencyType native projection remains held, as in other
 // selected Translator.Exp2 callers.
 condition:=x.Exp2(cond.Inner(),rt.Some(PathCondition.AsDepType()))
 thn:=rt.As[*Seqn](x.Stmt(then))
 if _,known:=sourceParsedSeqnFieldsOf(thn);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed If then block"})}
 mapped:=sourceoption.None[*Seqn]()
 if optional.IsDefined(){
    value:=x.Stmt(optional.Get())
    var block *Seqn
    if existing,ok:=value.(*Seqn);ok{
        if _,known:=sourceParsedSeqnFieldsOf(existing);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed If else block"})};block=existing
    }else{
        statements:=sourcewriterlist.Literal(value)
        declarations:=sourcewriterlist.Nil[Declaration]()
        p:=value.Pos();i:=value.Info()
        block,known=newSourceParsedSeqn(sourceParsedSeqnFields{statements:statements,declarations:declarations},p,i,NoTrafos)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed If else singleton"})}
    }
    mapped=sourceoption.Some(block)
 }
 var els *Seqn
 if mapped.IsDefined(){els=mapped.Get()}else{els=actualSourceParsedEmptyStmt()}
 return attachMeta(func(p Position,i Info,e ErrorTrafo)Stmt{return NewIf(condition,thn,els,p,i,e)},position(),info,NoTrafos)
}
