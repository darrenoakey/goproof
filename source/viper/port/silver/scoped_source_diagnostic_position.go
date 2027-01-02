// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Actual Position.scala92–136 SourcePosition constructor,
// StructuralEquality eager zero hash and independent line/column lazies.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourceDiagnosticPositionOwner struct{
 self *SourcePosition
 file *rt.Path
 start HasLineColumn
 end sourceoption.Option[HasLineColumn]
 members sourcewriterlist.List[any]
 line,column rt.Lazy[int]
}
func sourceDiagnosticLineColumnKnown(p HasLineColumn)bool{
 switch x:=p.(type){
 case *FilePosition:return x!=nil
 case *LineColumnPosition:return x!=nil
 default:return false
 }
}
func newSourceDiagnosticPosition(file *rt.Path,start HasLineColumn,end sourceoption.Option[HasLineColumn])(*SourcePosition,bool){
 if !sourceDiagnosticLineColumnKnown(start)||!end.Known()||end.IsDefined()&&!sourceDiagnosticLineColumnKnown(end.Get()){return nil,false}
 x:=NewSourcePosition(file,start,sourcePDelimitedProjection(end))
 // Actual equalityDefiningMembers file :: start :: end :: Nil.
 members:=sourcewriterlist.Cons[any](pathOrNull(file),sourcewriterlist.Cons[any](start,sourcewriterlist.Cons[any](end,sourcewriterlist.Nil[any]())))
 x.sourceDiagnostic=&sourceDiagnosticPositionOwner{self:x,file:file,start:start,end:end,members:members}
 _,known:=sourceDiagnosticPositionFields(x);return x,known
}
func sourceDiagnosticPositionFields(x *SourcePosition)(*sourceDiagnosticPositionOwner,bool){
 if x==nil||x.sourceDiagnostic==nil||x.Self()!=x{return nil,false}
 o:=x.sourceDiagnostic
 return o,o.self==x&&o.file==x.file&&o.start==x.start&&sourceDiagnosticLineColumnKnown(o.start)&&
  o.end.Known()&&o.end.IsDefined()==x.end.IsDefined()&&(o.end.IsEmpty()||sourceDiagnosticLineColumnKnown(o.end.Get())&&o.end.Get()==x.end.Get())&&o.members.Known()
}
func sourcePNodeErrorPosition(n PNode)(Position,bool){
 if !sourcePNodeOwned(n){return nil,false}
 p:=n.Pos()
 if begin,ok:=p.F1.(*FilePosition);ok{
    if end,ok:=p.F2.(HasLineColumn);ok{
        return newSourceDiagnosticPosition(begin.File(),begin,sourceoption.Some(end))
    }
    file:=begin.File();line:=begin.Line();column:=begin.Column()
    return newSourceDiagnosticPosition(file,NewLineColumnPosition(line,column),sourceoption.None[HasLineColumn]())
 }
 return p.F1,true
}
