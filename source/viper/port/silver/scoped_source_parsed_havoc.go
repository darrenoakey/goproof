// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala213–230 actual Option and retained List fields.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourceParsedHavocOwner struct{
 self Stmt
 vars sourcewriterlist.List[*LocalVarDecl]
 scope sourcewriterlist.List[Declaration]
 lhs sourceoption.Option[Exp]
 exp ResourceAccess
 check sourcewriterlist.List[*ConsistencyError]
}
func sourceParsedHavocMarked(s Stmt)bool{
 switch x:=s.(type){case *Quasihavoc:return x!=nil&&x.sourceHavoc!=nil;case *Quasihavocall:return x!=nil&&x.sourceHavoc!=nil};return false
}
func sourceParsedHavocInputs(lhs sourceoption.Option[Exp],exp ResourceAccess)bool{
 return lhs.Known()&&sourcePureFunctionNodeOwned(exp)&&(lhs.IsEmpty()||sourcePureFunctionNodeOwned(lhs.Get()))
}
func newSourceParsedHavoc(lhs sourceoption.Option[Exp],exp ResourceAccess,pos Position,info Info,trafo ErrorTrafo)(*Quasihavoc,bool){
 if !sourceParsedHavocInputs(lhs,exp){return nil,false}
 x:=NewQuasihavoc(sourcePDelimitedProjection(lhs),exp,pos,info,trafo)
 x.sourceHavoc=&sourceParsedHavocOwner{self:x,lhs:lhs,exp:exp}
 _,known:=sourceParsedHavocFields(x);return x,known
}
func newSourceParsedHavocall(vars sourcewriterlist.List[*LocalVarDecl],lhs sourceoption.Option[Exp],exp ResourceAccess,pos Position,info Info,trafo ErrorTrafo)(*Quasihavocall,bool){
 if !vars.Known()||!sourcewriterlist.Forall(vars,func(v *LocalVarDecl)bool{return sourcePureFunctionNodeOwned(v)})||!sourceParsedHavocInputs(lhs,exp){return nil,false}
 scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](vars);if !known{return nil,false}
 // Actual eager scopedDecls=vars: same source List cell, no map.
 x:=NewQuasihavocall(vars.Values(),sourcePDelimitedProjection(lhs),exp,pos,info,trafo)
 x.scopedDecls=scope.Values()
 x.sourceHavoc=&sourceParsedHavocOwner{self:x,vars:vars,scope:scope,lhs:lhs,exp:exp}
 _,known=sourceParsedHavocFields(x);return x,known
}
func sourceParsedHavocFields(s Stmt)(*sourceParsedHavocOwner,bool){
 if !sourceParsedHavocMarked(s)||!sourcePureFunctionNodeOwned(s){return nil,false}
 var o *sourceParsedHavocOwner;var lhs rt.Option[Exp];var exp ResourceAccess
 switch x:=s.(type){
 case *Quasihavoc:
    o=x.sourceHavoc;lhs=x.lhs;exp=x.exp
    if o.vars.Known()||o.scope.Known(){return nil,false}
 case *Quasihavocall:
    o=x.sourceHavoc;lhs=x.lhs;exp=x.exp
    if !sourceProgramListMatches(o.vars,x.vars)||!sourceProgramListMatches(o.scope,x.scopedDecls)||!sourcewriterlist.Forall(o.vars,func(v *LocalVarDecl)bool{return sourcePureFunctionNodeOwned(v)}){return nil,false}
    scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](o.vars);if !known{return nil,false};same,known:=sourcewriterlist.Same(scope,o.scope);if !known||!same{return nil,false}
 }
 if o.self!=s||o.exp!=exp||!sourceParsedHavocInputs(o.lhs,exp)||!sourceCallableOptionSlot(lhs,o.lhs){return nil,false}
 return o,true
}
func sourceParsedHavocNodes(s Stmt)(sourcewriterlist.List[Node],bool){
 var no sourcewriterlist.List[Node]
 o,known:=sourceParsedHavocFields(s);if !known{return no,false}
 // Option.toSeq uses Nil or a fresh singleton List; actual receiver
 // vars is already a List before original concat and :+.
 lhs:=sourcewriterlist.Nil[Node]()
 if o.lhs.IsDefined(){lhs=sourcewriterlist.Literal[Node](o.lhs.Get())}
 if o.vars.Known(){
    vars,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Node](o.vars);if !known{return no,false}
    lhs=sourcewriterlist.Concat(vars,lhs)
 }
 return sourcewriterlist.AppendOne(lhs,Node(o.exp)),true
}
func sourceParsedHavocWithMeta(s Stmt,second []any)(Stmt,bool){
 o,known:=sourceParsedHavocFields(s);if !known||len(second)!=3{return nil,false}
 c:=s.Children();offset:=0
 if all,ok:=s.(*Quasihavocall);ok{
    if len(c)!=3||!sourceProgramMetadataSlot(c[0],all.vars,o.vars){return nil,false};offset=1
 }else if len(c)!=2{return nil,false}
 if !sourceCallableOptionSlot(c[offset],o.lhs)||!sourceParsedFixedSlotMatches(c[offset+1],o.exp){return nil,false}
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 if offset==1{return newSourceParsedHavocall(o.vars,o.lhs,o.exp,pos,info,trafo)}
 return newSourceParsedHavoc(o.lhs,o.exp,pos,info,trafo)
}

// Actual two independent Check regions in the existing same lazy.
// Inner NoResult visitor and diagnostic formatter remain native held.
func sourceParsedHavocCheck(s Stmt)[]*ConsistencyError{
 o,known:=sourceParsedHavocFields(s);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc Check owner"})}
 var cell *rt.Lazy[[]*ConsistencyError];var label string
 switch x:=s.(type){case *Quasihavoc:cell=&x.check;label="quasihavoc";case *Quasihavocall:cell=&x.check;label="quasihavocall"}
 result,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    noResult:=sourcewriterlist.Nil[*ConsistencyError]()
    if !Consistency.NoResult(s){noResult=sourcewriterlist.Literal(NewConsistencyError("Result variables are only allowed in postconditions of functions.",s.Pos()))}
    subtype:=sourcewriterlist.Nil[*ConsistencyError]()
    if o.lhs.IsDefined(){
        valid,known:=sourceQuantifiedBoolSubtype(o.lhs.Get());if !known{return nil,false}
        if !valid{
            message:=fmt.Sprintf("Left side of %s implication must be of type Bool, but found %s",label,rt.Str(o.exp.Typ()))
            subtype=sourcewriterlist.Literal(NewConsistencyError(message,o.exp.Pos()))
        }
    }
    o.check=sourcewriterlist.Concat(noResult,subtype);return o.check.Values(),true
 },func(native []*ConsistencyError)bool{return sourceProgramListMatches(o.check,native)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc Check"})};return result
}
