// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala40–153/164–168 selected fixed statement Check
// branches with actual source purity/subtype and preorder noResult.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceSelectedNoClass(n Node,match func(Node)bool)(bool,bool){
 found:=false
 known:=sourceProgramPreorder(n,func(v Node)bool{if match(v){found=true;return false};return true},make(map[Node]bool))
 if found{return false,true};return known,known
}
func sourceCheckNoResult(s Stmt)(sourcewriterlist.List[*ConsistencyError],bool){
 none,known:=sourceSelectedNoClass(s,func(n Node)bool{_,ok:=n.(*Result);return ok})
 if !known{return sourcewriterlist.List[*ConsistencyError]{},false}
 if !none{return sourcewriterlist.Literal(NewConsistencyError("Result variables are only allowed in postconditions of functions.",s.Pos())),true}
 return sourcewriterlist.Nil[*ConsistencyError](),true
}
func sourceCheckPureList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 pure,known:=sourceQuantifiedPure(e)
 if !known{return sourcewriterlist.List[*ConsistencyError]{},false}
 if pure{return sourcewriterlist.Nil[*ConsistencyError](),true}
 return sourcewriterlist.Literal(NewConsistencyError(fmt.Sprintf("%s is non pure and appears where only pure expressions are allowed.",rt.Str(e)),e.Pos())),true
}
func sourceCheckBoolList(e Exp,prefix string)(sourcewriterlist.List[*ConsistencyError],bool){
 valid,known:=sourceQuantifiedBoolSubtype(e)
 if !known{return sourcewriterlist.List[*ConsistencyError]{},false}
 if valid{return sourcewriterlist.Nil[*ConsistencyError](),true}
 return sourcewriterlist.Literal(NewConsistencyError(prefix+rt.Str(e.Typ()),e.Pos())),true
}
func sourceFixedStatementCheckParts(s Stmt)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 noResultThenBool:=func(get func()Exp,kind string)(sourcewriterlist.List[*ConsistencyError],bool){
    first,known:=sourceCheckNoResult(s);if !known{return no,false}
    second,known:=sourceCheckBoolList(get(),"Assertion to "+kind+" must be of type Bool, but found ");if !known{return no,false}
    return sourcewriterlist.Concat(first,second),true
 }
 assignment:=func(lhs func()Lhs,rhs func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    first,known:=sourceCheckNoResult(s);if !known{return no,false}
    pure,known:=sourceCheckPureList(rhs());if !known{return no,false}
    result:=sourcewriterlist.Concat(first,pure)
    a,b:=rhs().Typ(),lhs().Typ();same,known:=sourceSingletonDomainSubtype(a,b);if !known{return no,false}
    if same{return sourcewriterlist.Concat(result,sourcewriterlist.Nil[*ConsistencyError]()),true}
    message:=fmt.Sprintf("Right-hand side %s is not assignable to left-hand side %s.",rt.Str(rhs()),rt.Str(lhs()))
    return sourcewriterlist.Concat(result,sourcewriterlist.Literal(NewConsistencyError(message,lhs().Pos()))),true
 }
 wandCheck:=func(w func()*MagicWand)(sourcewriterlist.List[*ConsistencyError],bool){
    first,known:=sourceCheckNoResult(s);if !known{return no,false}
    same,known:=sourceSingletonDomainSubtype(w().Typ(),Wand);if !known{return no,false}
    second:=sourcewriterlist.Nil[*ConsistencyError]()
    if !same{second=sourcewriterlist.Literal(NewConsistencyError(fmt.Sprintf("Expected wand but found %s (%s)",rt.Str(w().Typ()),rt.Str(w())),w().Pos()))}
    return sourcewriterlist.Concat(first,second),true
 }
 switch x:=s.(type){
 case *LocalVarAssign:return assignment(x.Lhs,x.Rhs)
 case *FieldAssign:return assignment(x.Lhs,x.Rhs)
 case *Assert:return noResultThenBool(x.Exp,"assert")
 case *Inhale:return noResultThenBool(x.Exp,"inhale")
 case *Exhale:return noResultThenBool(x.Exp,"exhale")
 case *Assume:return sourceCheckBoolList(x.Exp(),"Assertion to assume must be of type Bool, but found ")
 case *Fold,*Unfold:return sourceCheckNoResult(s)
 case *Package:return wandCheck(x.Wand)
 case *Apply:return wandCheck(x.Exp)
 case *If:
    first,known:=sourceCheckPureList(x.Cond());if !known{return no,false}
    second,known:=sourceCheckBoolList(x.Cond(),"If condition must be of type Bool, but found ");if !known{return no,false}
    result:=sourcewriterlist.Concat(first,second)
    third,known:=sourceCheckNoResult(s);if !known{return no,false}
    return sourcewriterlist.Concat(result,third),true
 }
 return no,false
}
func sourceFixedStatementCheck(s Stmt)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !sourceParsedProductAdmitted(s){return no,false}
 var cell *rt.Lazy[[]*ConsistencyError]
 switch x:=s.(type){
 case *LocalVarAssign:cell=&x.check
 case *FieldAssign:cell=&x.check
 case *Assert:cell=&x.check
 case *Inhale:cell=&x.check
 case *Exhale:cell=&x.check
 case *Assume:cell=&x.check
 case *Fold:cell=&x.check
 case *Unfold:cell=&x.check
 case *Package:cell=&x.check
 case *Apply:cell=&x.check
 case *If:cell=&x.check
 default:return no,false
 }
 carrier,ok:=s.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=s{return no,false}
 _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceFixedStatementCheckParts(s);if !known{return nil,false}
    base.sourceConcreteCheck=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(base.sourceConcreteCheck,v)})
 return base.sourceConcreteCheck,known
}
