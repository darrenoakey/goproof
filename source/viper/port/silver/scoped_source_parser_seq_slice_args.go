// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1316–1319 actual PSeqSlice args source List,
// separate Option.toSeq then List concat and right-associative prepend.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserSliceOptionSeq(v sourceoption.Option[PExp])(sourcewriterlist.List[PExp],bool){
    var no sourcewriterlist.List[PExp]
    if !v.Known(){return no,false}
    if v.IsEmpty(){return sourcewriterlist.Nil[PExp](),true}
    value:=v.Get()
    if !sourcePNodeOwned(value){return no,false}
    return sourcewriterlist.Literal(value),true
}
func sourceParserSeqSliceArgs(seq PExp,s,e sourceoption.Option[PExp])(sourcewriterlist.List[PExp],bool){
    var no sourcewriterlist.List[PExp]
    if !sourcePNodeOwned(seq){return no,false}
    // Original s.toSeq and e.toSeq independent List receiver,
    // then actual ++ with shared tail (List :::).
    start,known:=sourceParserSliceOptionSeq(s);if !known{return no,false}
    end,known:=sourceParserSliceOptionSeq(e);if !known{return no,false}
    suffix:=sourcewriterlist.Concat(start,end)
    return sourcewriterlist.Cons(seq,suffix),true
}
