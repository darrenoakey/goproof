// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala75–96 and Visitor.scala15–21 actual preorder selected
// source abstract predicate checks and independent List receiver concat.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
func sourceProgramPreorder(n Node,visit func(Node)bool,active map[Node]bool)bool{
 if !sourcePureFunctionNodeOwned(n)||active[n]||visit==nil{return false}
 active[n]=true;defer delete(active,n)
 // Actual f.isDefinedAt / apply selected callback before subs(n).
 if !visit(n){return false}
 if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){return sourceLegacyTriggerForeach(t,func(c Node)bool{return sourceProgramPreorder(c,visit,active)})}
 if x,ok:=sourceOutlineVisitorMarked(n);ok{return sourceOutlineVisitorForeach(x,func(c Node)bool{return sourceProgramPreorder(c,visit,active)})}
 children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return false}
 child:=func(v Node)bool{return sourceProgramPreorder(v,visit,active)}
 if children.list.Known(){return sourcewriterlist.Forall(children.list,child)}
 for i:=0;i<children.vector.Len();i++{if !child(children.vector.At(i)){return false}}
 return true
}
func sourceProgramAbstractUsageIn(p *Program,n Node)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 errors:=sourcewriterlist.Nil[*ConsistencyError]()
 check:=func(loc *PredicateAccess,pos Position)bool{
    if !sourcePureFunctionNodeOwned(loc){return false}
    name:=loc.PredicateName()
    p.PredicatesByName()
    found:=sourceProgramNameGet(&p.sourceProgram.predicatesNames,name)
    if found.IsDefined(){
        _,body,known:=sourceProgramPredicateCallFields(found.Get());if !known{return false}
        if body.IsEmpty(){
            // Original failure-only formatting still existing native
            // projection, not newly admitted as source pretty behavior.
            message:=fmt.Sprintf("Cannot unfold %s because %s  is abstract.",rt.Str(loc),loc.PredicateName())
            errors=sourcewriterlist.AppendOne(errors,NewConsistencyError(message,pos))
        }
    }
    return true
 }
 visit:=func(n Node)bool{
    switch v:=n.(type){
    case *Fold:
        loc,ok:=v.Acc().Loc().(*PredicateAccess);if !ok{return false};return check(loc,v.Pos())
    case *Unfold:
        loc,ok:=v.Acc().Loc().(*PredicateAccess);if !ok{return false};return check(loc,v.Pos())
    case *Unfolding:
        loc,ok:=v.Acc().Loc().(*PredicateAccess);if !ok{return false};return check(loc,v.Pos())
    default:return true
    }
 }
 if !sourceProgramPreorder(n,visit,make(map[Node]bool)){return no,false}
 return errors,true
}
func sourceProgramAbstractUsage(p *Program)[]*ConsistencyError{
 fields,known:=ScopedSourceProgramFieldsOf(p);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program abstract usage owner"})}
 o:=p.sourceProgram
 result,known:=p.checkAbstractPredicatesUsage.GetQualified(func()([]*ConsistencyError,bool){
    predicates,known:=sourcewriterlist.CovariantView[*Predicate,Node](fields.Predicates);if !known{return nil,false}
    functions,known:=sourcewriterlist.CovariantView[*Function,Node](fields.Functions);if !known{return nil,false}
    prefix:=sourcewriterlist.Concat(predicates,functions)
    methods,known:=sourcewriterlist.CovariantView[*Method,Node](fields.Methods);if !known{return nil,false}
    nodes:=sourcewriterlist.Concat(prefix,methods)
    errors,known:=sourcewriterlist.FlatMapSeq(nodes,func(n Node)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){v,known:=sourceProgramAbstractUsageIn(p,n);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},known})
    if !known{return nil,false};o.abstractUsage=errors;return errors.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.abstractUsage,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program abstract usage"})};return result
}
