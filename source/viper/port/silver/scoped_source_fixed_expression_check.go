// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Expression.scala76–103/257–258/326–371/502–571 selected Check.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
func sourceFixedExpressionCheckParts(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 equalType:=func(left,right func()Exp,prefix string)(sourcewriterlist.List[*ConsistencyError],bool){
    a,b:=left().Typ(),right().Typ();same,k:=SourceTypeEqual(a,b);if !k{return no,false}
    if same{return sourcewriterlist.Nil[*ConsistencyError](),true}
    return sourcewriterlist.Literal(NewConsistencyError(prefix+rt.Str(left().Typ())+" and "+rt.Str(right().Typ()),left().Pos())),true
 }
 actualType:=func(get func()Exp,want Type,label string)(sourcewriterlist.List[*ConsistencyError],bool){
    same,k:=SourceTypeEqual(get().Typ(),want);if !k{return no,false}
    if same{return sourcewriterlist.Nil[*ConsistencyError](),true}
    return sourcewriterlist.Literal(NewConsistencyError(label+rt.Str(get().Typ()),get().Pos())),true
 }
 permission:=func(left,right func()Exp,ltyp,rtyp Type,lmsg,rmsg string)(sourcewriterlist.List[*ConsistencyError],bool){
    a,k:=actualType(left,ltyp,lmsg);if !k{return no,false}
    b,k:=actualType(right,rtyp,rmsg);if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 }
 equality:=func(left,right func()Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    // Original Seq(left,right) literal then complete flatMap before type demand.
    args:=sourcewriterlist.Literal(left(),right())
    first,k:=sourcewriterlist.FlatMapSeq(args,func(v Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
       result,k:=sourceCheckPureList(v);return result,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k
    });if !k{return no,false}
    second,k:=equalType(left,right,"expected the same type, but got ");if !k{return no,false}
    return sourcewriterlist.Concat(first,second),true
 }
 switch x:=e.(type){
 case *EqCmp:return equality(x.Left,x.Right)
 case *NeCmp:return equality(x.Left,x.Right)
 case *Or:
    a,k:=sourceCheckPureList(x.Left());if !k{return no,false}
    b,k:=sourceCheckPureList(x.Right());if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 case *Implies:return sourceCheckPureList(x.Left())
 case *Not:return sourceCheckPureList(x.Exp())
 case *InhaleExhaleExp:
    a,k:=sourceCheckBoolList(x.In(),"First parameter to inhale-exhale assertion must be of Bool type, but found ");if !k{return no,false}
    b,k:=sourceCheckBoolList(x.Ex(),"Second parameter to inhale-exhale assertion must be of Bool type, but found ");if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 case *FractionalPerm:return permission(x.Left,x.Right,Int,Int,"Numerator type of fractional permission must be Int, but found ","Denominator type of fractional permission must be Int, but found ")
 case *PermDiv:return permission(x.Left,x.Right,Perm,Int,"First parameter of permission division expression must be Perm, but found ","Second parameter of permission division expression must be Int, but found ")
 case *PermPermDiv:return permission(x.Left,x.Right,Perm,Perm,"First parameter of permission division expression must be Perm, but found ","Second parameter of permission-permission division expression must be Perm, but found ")
 case *CondExp:
    a,k:=sourceCheckBoolList(x.Cond(),"Condition must be of Bool type, but found ");if !k{return no,false}
    b,k:=sourceCheckPureList(x.Cond());if !k{return no,false}
    result:=sourcewriterlist.Concat(a,b)
    c,k:=equalType(x.Thn,x.Els,"Second and third parameter types of conditional expression must match, but found ");if !k{return no,false}
    return sourcewriterlist.Concat(result,c),true
 case *Unfolding:return sourceCheckPureList(x.Body())
 case *Asserting:return sourceCheckPureList(x.Body())
 case *Applying:
    valid,k:=sourceSingletonDomainSubtype(x.Wand().Typ(),Wand);if !k{return no,false}
    a:=sourcewriterlist.Nil[*ConsistencyError]()
    if !valid{a=sourcewriterlist.Literal(NewConsistencyError(fmt.Sprintf("Expected wand but found %s (%s)",rt.Str(x.Wand().Typ()),rt.Str(x.Wand())),x.Wand().Pos()))}
    b,k:=sourceCheckPureList(x.Body());if !k{return no,false}
    return sourcewriterlist.Concat(a,b),true
 case *Old:return sourceCheckPureList(x.Exp())
 case *LabelledOld:return sourceCheckPureList(x.Exp())
 case *Let:
    result:=sourcewriterlist.Nil[*ConsistencyError]()
    valid,k:=sourceSingletonDomainSubtype(x.Exp().Typ(),x.Variable().Typ());if !k{return no,false}
    if !valid{
       msg:=fmt.Sprintf("Let-bound variable %s is of type %s, but bound expression is of type %s",x.Variable().Name(),rt.Str(x.Variable().Typ()),rt.Str(x.Exp().Typ()))
       result=sourcewriterlist.Concat(result,sourcewriterlist.Literal(NewConsistencyError(msg,x.Exp().Pos())))
    }
    pure,k:=sourceQuantifiedPure(x.Exp());if !k{return no,false}
    if !pure{result=sourcewriterlist.Concat(result,sourcewriterlist.Literal(NewConsistencyError(fmt.Sprintf("Let expression '%s' is not pure",rt.Str(x.Exp())),x.Exp().Pos())))}
    return result,true
 }
 return no,false
}
func sourceFixedExpressionCheck(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !sourcePureFunctionNodeOwned(e){return no,false}
 var cell *rt.Lazy[[]*ConsistencyError]
 switch x:=e.(type){
 case *EqCmp:cell=&x.check
 case *NeCmp:cell=&x.check
 case *Or:cell=&x.check
 case *Implies:cell=&x.check
 case *Not:cell=&x.check
 case *InhaleExhaleExp:cell=&x.check
 case *FractionalPerm:cell=&x.check
 case *PermDiv:cell=&x.check
 case *PermPermDiv:cell=&x.check
 case *CondExp:cell=&x.check
 case *Unfolding:cell=&x.check
 case *Applying:cell=&x.check
 case *Asserting:cell=&x.check
 case *Old:cell=&x.check
 case *LabelledOld:cell=&x.check
 case *Let:cell=&x.check
 default:return no,false
 }
 carrier,ok:=e.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=e{return no,false}
 _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceFixedExpressionCheckParts(e);if !known{return nil,false}
    base.sourceConcreteCheck=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(base.sourceConcreteCheck,v)})
 return base.sourceConcreteCheck,known
}
