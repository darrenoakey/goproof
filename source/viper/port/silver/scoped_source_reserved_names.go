// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original FastParser.scala167–202 immutable Set literal, case-object
// hash and Consistency.scala44 reservedNames actual HashSet.map.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/rt"
)
type sourceKeywordTag struct{value PKeyword;tag string}
func sourceBasicKeywordArguments()[]sourceKeywordTag{
 // Stable actual syntax objects in source literal argument order.
 // The tag table is technical case-object hash admission, not a source Tuple2.
 return []sourceKeywordTag{
    {ResultObj,"Result"},
    {IntObj,"Int"},{PermObj,"Perm"},{BoolObj,"Bool"},{RefObj,"Ref"},{RationalObj,"Rational"},
    {True,"True"},{False,"False"},{Null,"Null"},{ImportObj,"Import"},
    {PKw_MethodObj,"Method"},{PKw_FunctionObj,"Function"},{PredicateObj,"Predicate"},{PKw_DomainObj,"Domain"},{Axiom,"Axiom"},{Var,"Var"},{Returns,"Returns"},{FieldObj,"Field"},{Define,"Define"},{Interpretation,"Interpretation"},
    {Requires,"Requires"},{Ensures,"Ensures"},{Invariant,"Invariant"},
    {FoldObj,"Fold"},{UnfoldObj,"Unfold"},{InhaleObj,"Inhale"},{ExhaleObj,"Exhale"},{New,"New"},{AssertObj,"Assert"},{AssumeObj,"Assume"},{PackageObj,"Package"},{ApplyObj,"Apply"},{QuasihavocObj,"Quasihavoc"},{QuasihavocallObj,"Quasihavocall"},
    {WhileObj,"While"},{IfObj,"If"},{Elseif,"Elseif"},{Else,"Else"},{GotoObj,"Goto"},{LabelObj,"Label"},
    {Seq,"Seq"},{Set,"Set"},{Multiset,"Multiset"},{Union,"Union"},{Intersection,"Intersection"},{Setminus,"Setminus"},{Subset,"Subset"},
    {Map,"Map"},{Range,"Range"},{PKwOp_DomainObj,"Domain"},
    {UnfoldingObj,"Unfolding"},{In,"In"},{ApplyingObj,"Applying"},{AssertingObj,"Asserting"},
    {OldObj,"Old"},{LhsObj,"Lhs"},{LetObj,"Let"},{ForallObj,"Forall"},{ExistsObj,"Exists"},{Forperm,"Forperm"},
    {Acc,"Acc"},{Wildcard,"Wildcard"},{Write,"Write"},{None,"None"},{Epsilon,"Epsilon"},{PermObj,"Perm"},{Unique,"Unique"},
 }
}
var sourceBasicKeywordSet rt.Lazy[scalachamp.Set[PKeyword]]
func sourceActualBasicKeywords()scalachamp.Set[PKeyword]{
 return sourceBasicKeywordSet.Get(func()scalachamp.Set[PKeyword]{
    args:=sourceBasicKeywordArguments()
    ops,known:=sourceParserAllKeywordOps()
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual basicKeywords source law"})}
    builder,known:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual basicKeywords source builder"})}
    // Original immutable.Set.apply varargs→newBuilder.addAll. The
    // varargs physical array projection remains held.
    for _,arg:=range args{if !builder.Add(arg.value){panic(SourceAnnotationInfoUnavailable{Stage:"actual basicKeywords source element"})}}
    return builder.Result()
 })
}
func sourceConsistencyReservedNames(c *ConsistencyT)(scalachamp.Set[string],bool){
 var no scalachamp.Set[string]
 native,known:=c.reservedNames.GetQualified(func()(rt.Set[string],bool){
    receiver:=sourceActualBasicKeywords()
    ops,known:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false})
    if !known{return rt.Set[string]{},false}
    // Actual promoted immutable.HashSet.map uses HashSet's factory.
    builder,known:=scalachamp.NewBuilder(ops,scalachamp.HashSetFactory);if !known{return rt.Set[string]{},false}
    if !receiver.Each(func(k PKeyword)bool{return builder.Add(k.Keyword())}){return rt.Set[string]{},false}
    c.sourceReservedNames=builder.Result()
    var values []string
    if !c.sourceReservedNames.Each(func(k string)bool{values=append(values,k);return true}){return rt.Set[string]{},false}
    return rt.SetOf(values...),true
 },func(v rt.Set[string])bool{
    if !c.sourceReservedNames.Valid()||c.sourceReservedNames.Len()!=v.Len(){return false}
    projection:=v.ToSeq();i:=0
    return c.sourceReservedNames.Each(func(k string)bool{if i>=len(projection)||projection[i]!=k{return false};i++;return true})
 })
 if !known||native.Len()!=c.sourceReservedNames.Len(){return no,false}
 return c.sourceReservedNames,true
}
func sourceValidUserDefinedIdentifier(c *ConsistencyT,name string)(bool,bool){
 if !c.ValidIdentifier(name){return false,true}
 names,known:=sourceConsistencyReservedNames(c);if !known{return false,false}
 contains,known:=names.Contains(name);return !contains,known
}
