// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original FastMessage.scala case class, Position/Common equality and
// FastMessaging.sortmessages List.sortWith then independent distinct.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceDiagnosticPathEqual(a,b *rt.Path)(bool,bool){
 if a==nil||b==nil{return a==b,true}
 return rt.SourceCanonicalPathEqual(a,b)
}
func sourceDiagnosticLineColumnEqual(a,b HasLineColumn)(bool,bool){
 if !sourceDiagnosticLineColumnKnown(a)||!sourceDiagnosticLineColumnKnown(b){return false,false}
 if a==b{return true,true}
 switch x:=a.(type){
 case *FilePosition:
    y,ok:=b.(*FilePosition);if !ok{return false,true}
    // Actual Scala case-class generated primitive comparisons first.
    if x.vline!=y.vline||x.col!=y.col{return false,true}
    return sourceDiagnosticPathEqual(x.file,y.file)
 case *LineColumnPosition:
    y,ok:=b.(*LineColumnPosition);if !ok{return false,true};return x.line==y.line&&x.column==y.column,true
 }
 return false,false
}
func sourceDiagnosticPositionEqual(a,b *SourcePosition)(bool,bool){
 u,known:=sourceDiagnosticPositionFields(a);if !known{return false,false}
 v,known:=sourceDiagnosticPositionFields(b);if !known{return false,false}
 if a==b{return true,true}
 // Original Common.StructuralEquality equalityDefiningMembers List.
 return sourcewriterlist.Equal(u.members,v.members,func(a,b any)(bool,bool){
    switch x:=a.(type){
    case nil:return b==nil,true
    case *rt.Path:
        if b==nil{return false,true};y,ok:=b.(*rt.Path);if !ok{return false,false};return sourceDiagnosticPathEqual(x,y)
    case HasLineColumn:
        y,ok:=b.(HasLineColumn);if !ok{return false,false};return sourceDiagnosticLineColumnEqual(x,y)
    case sourceoption.Option[HasLineColumn]:
        y,ok:=b.(sourceoption.Option[HasLineColumn]);if !ok||!x.Known()||!y.Known(){return false,false}
        if sourceoption.Same(x,y){return true,true}
        if x.IsEmpty()||y.IsEmpty(){return false,true}
        return sourceDiagnosticLineColumnEqual(x.Get(),y.Get())
    default:return false,false
    }
 })
}
func sourceFastMessageKnown(m *FastMessage)bool{if m==nil{return false};_,known:=sourceDiagnosticPositionFields(m.pos);return known}
func sourceFastMessageEqual(a,b *FastMessage)(bool,bool){
 if !sourceFastMessageKnown(a)||!sourceFastMessageKnown(b){return false,false}
 if a==b{return true,true}
 if a.error_!=b.error_{return false,true}
 same,known:=SourceCauseStringEqual(a.label,b.label);if !known||!same{return same,known}
 return sourceDiagnosticPositionEqual(a.pos,b.pos)
}
func sourceFastMessageHash(m *FastMessage)(uint32,bool){
 if !sourceFastMessageKnown(m){return 0,false}
 label,known:=scalavalue.ScalaUTF16StringHash(m.label);if !known{return 0,false}
 flag:=uint32(1237);if m.error_{flag=1231}
 return scalavalue.ScalaCaseClassValueHash("FastMessage",label,uint32(m.pos.HashCode()),flag)
}
func sourceFastMessagingSort(v sourcewriterlist.List[*FastMessage])(sourcewriterlist.List[*FastMessage],bool){
 var no sourcewriterlist.List[*FastMessage]
 if !v.Known()||!sourcewriterlist.Forall(v,sourceFastMessageKnown){return no,false}
 less:=func(a,b *FastMessage)bool{return a.Line()<b.Line()||(a.Line()==b.Line()&&a.Column()<b.Column())}
 // Ordering.fromLessThan compare actually probes both directions
 // only when the first predicate returns false.
 sorted,known:=sourcewriterlist.Sorted(v,func(a,b *FastMessage)int{if less(a,b){return -1};if less(b,a){return 1};return 0})
 if !known{return no,false}
 ops,known:=scalachamp.NewOps(sourceFastMessageHash,sourceFastMessageEqual,func(a,b *FastMessage)(bool,bool){return a==b,sourceFastMessageKnown(a)&&sourceFastMessageKnown(b)})
 if !known{return no,false}
 seen,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return no,false}
 return sourcewriterlist.DistinctQualified(sorted,seen.Add)
}
