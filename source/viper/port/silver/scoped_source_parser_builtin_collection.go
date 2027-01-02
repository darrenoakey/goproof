// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser.scala726–734 actual generic collection literal parser
// retained Option, independent filter/map length, original update(Nil).
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourceParserBuiltinCollection[T,E,U any](b *FastParserBase,types func()fastparse.P[T],element func()fastparse.P[E],empty func(sourceoption.Option[*PGrouped[T]],*PGrouped[*PDelimited[E,*PReserved]])U,nonEmpty func(*PGrouped[*PDelimited[E,*PReserved]])U)fastparse.P[U]{
    type parts=rt.Tuple2[sourceoption.Option[*PGrouped[T]],*PGrouped[*PDelimited[E,*PReserved]]]
    return fastparse.Def("builtinConstructor",func()fastparse.P[U]{
        // Original by-name type then optional grouped result,
        // independent by-name element parser and actual argList.
        annotation:=fastparse.Map(fastparse.Opt(fpLw(b.brackets(types()))),sourceParserOption[*PGrouped[T]])
        both:=fastparse.Seq2NW(annotation,b.ArgList(element()))
        return fastparse.Map(fastparse.Filter(both,func(t parts)bool{
            if !sourcePNodeOwned(t.F2){panic(SourceAnnotationInfoUnavailable{Stage:"actual source builtin args filter"})}
            n,known:=sourcePDelimitedLength(t.F2.Inner())
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source builtin args length"})}
            return n==0||t.F1.IsEmpty()
        }),func(t parts)U{
            g:=t.F2
            // Original separate match-time length demand.
            n,known:=sourcePDelimitedLength(g.Inner());if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source builtin args map length"})}
            if n!=0{return nonEmpty(g)}
            // PGrouped.update(Nil) original left token before inner
            // delimited update, then right token and position.
            // Scala Nothing empty occurrence uses canonical Nil;
            // Go representation E has no positive payload here.
            left:=g.L()
            updated,known:=sourcePDelimitedUpdate(g.Inner(),sourcewriterlist.Nil[E]())
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source builtin empty update"})}
            actual:=NewPGrouped(left,updated,g.R(),g.Pos())
            return empty(t.F1,actual)
        })
    })
}
