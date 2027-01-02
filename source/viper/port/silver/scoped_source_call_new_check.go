// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala40–47/82–90 actual marked List NewStmt/MethodCall Check.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
func sourceMethodTargetsDistinct(targets sourcewriterlist.List[*LocalVar])(bool,bool){
 ops,k:=scalachamp.NewOps(SourceLocalVarHash,SourceLocalVarEqual,func(a,b *LocalVar)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)})
 if !k{return false,false}
 seen,k:=scalachamp.NewSourceDistinctSet(ops);if !k{return false,false}
 distinct,k:=sourcewriterlist.DistinctQualified(targets,seen.Add);if !k{return false,false}
 return distinct.Len()==targets.Len(),true
}
func sourceMethodVectorTargetsDistinct(targets sourcewritervec.SourceWriterEffectVector[*LocalVar])(bool,bool){
 if !targets.Known(){return false,false}
 ops,k:=scalachamp.NewOps(SourceLocalVarHash,SourceLocalVarEqual,func(a,b *LocalVar)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)})
 if !k{return false,false}
 seen,k:=scalachamp.NewSourceDistinctSet(ops);if !k{return false,false}
 var values []*LocalVar
 for i:=0;i<targets.Len();i++{
    target:=targets.At(i);added,k:=seen.Add(target);if !k{return false,false}
    if added{values=append(values,target)}
 }
 distinct,k:=sourcewritervec.BuildFrom(targets,values);if !k{return false,false}
 return distinct.Len()==targets.Len(),true
}
func sourceMethodVectorCheckParts(x *MethodCall)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 args,targets,k:=ScopedSourceMethodCallVectors(x);if !k{return no,false}
 result:=sourcewriterlist.Nil[*ConsistencyError]()
 none,k:=sourceSelectedNoClass(x,func(n Node)bool{_,ok:=n.(*Result);return ok});if !k{return no,false}
 if !none{result=sourcewriterlist.AppendOne(result,NewConsistencyError("Result variables are only allowed in postconditions of functions.",x.Pos()))}
 distinct,k:=sourceMethodVectorTargetsDistinct(targets);if !k{return no,false}
 if !distinct{result=sourcewriterlist.AppendOne(result,NewConsistencyError("Targets are not allowed to have duplicates",x.Pos()))}
 pure,k:=sourceApplicationPureVector(args);if !k{return no,false}
 return sourcewriterlist.AppendVector(result,pure),true
}
func sourceCallNewCheckParts(s Stmt)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 switch x:=s.(type){
 case *NewStmt:
    if _,k:=sourceNewStmtListFields(x);!k{return no,false}
    first,k:=sourceCheckNoResult(x);if !k{return no,false}
    valid,k:=sourceSingletonDomainSubtype(Ref,x.Lhs().Typ());if !k{return no,false}
    second:=sourcewriterlist.Nil[*ConsistencyError]()
    if !valid{second=sourcewriterlist.Literal(NewConsistencyError("Left-hand side of New statement must be Ref type, but found "+rt.Str(x.Lhs().Typ()),x.Lhs().Pos()))}
    return sourcewriterlist.Concat(first,second),true
 case *MethodCall:
    if ScopedSourceMethodCallVectorsMarked(x){return sourceMethodVectorCheckParts(x)}
    o,k:=sourceMethodCallListFields(x);if !k{return no,false}
    result:=sourcewriterlist.Nil[*ConsistencyError]()
    none,k:=sourceSelectedNoClass(x,func(n Node)bool{_,ok:=n.(*Result);return ok});if !k{return no,false}
    if !none{result=sourcewriterlist.AppendOne(result,NewConsistencyError("Result variables are only allowed in postconditions of functions.",x.Pos()))}
    distinct,k:=sourceMethodTargetsDistinct(o.targets);if !k{return no,false}
    if !distinct{result=sourcewriterlist.AppendOne(result,NewConsistencyError("Targets are not allowed to have duplicates",x.Pos()))}
    pure,k:=sourcewriterlist.FlatMapSeq(o.args,func(e Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
       v,k:=sourceCheckPureList(e);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k
    });if !k{return no,false}
    return sourcewriterlist.Concat(result,pure),true
 }
 return no,false
}
func sourceCallNewCheck(s Stmt)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 var cell *rt.Lazy[[]*ConsistencyError]
 switch x:=s.(type){
 case *NewStmt:if _,k:=sourceNewStmtListFields(x);!k{return no,false};cell=&x.check
 case *MethodCall:
    if ScopedSourceMethodCallVectorsMarked(x){if _,_,k:=ScopedSourceMethodCallVectors(x);!k{return no,false}}else{if _,k:=sourceMethodCallListFields(x);!k{return no,false}}
    cell=&x.check
 default:return no,false
 }
 carrier,ok:=s.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=s{return no,false}
 _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceCallNewCheckParts(s);if !known{return nil,false}
    base.sourceConcreteCheck=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(base.sourceConcreteCheck,v)})
 return base.sourceConcreteCheck,known
}
