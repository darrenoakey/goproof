// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Sanitizer.scala13–22/74–119/152–155 source Context calculation.
package silver
import("strconv";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceSanitizerContext struct{
 scope scalachamp.Set[string]; replacements scalachamp.Map[string,Exp];renaming scalachamp.Map[string,string]
 ops *scalachamp.Ops[string]
}
func sourceSanitizerFresh(name string,scope scalachamp.Set[string])(string,bool){
 if !scope.Valid(){return "",false};number:=int32(-1);fresh:=name
 for{exists,k:=scope.Contains(fresh);if !k{return "",false};if !exists{return fresh,true};number++;fresh=name+"$"+strconv.FormatInt(int64(number),10)}
}
func sourceSanitizerScopeAppendList(scope scalachamp.Set[string],list sourcewriterlist.List[string],ops *scalachamp.Ops[string])(scalachamp.Set[string],bool){
 var no scalachamp.Set[string]
 if !scope.SourceOpsMatches(ops)||!list.Known()||scope.Factory()!=scalachamp.SetFactory{return no,false}
 if scope.Len()==0{
    // Actual EmptySet generic View.Concat then Set.from. For selected
    // source List positive knownSize -1, use new source SetBuilder.
    if list.IsEmpty(){return scalachamp.Empty(ops,scalachamp.SetFactory)}
    b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!sourcewriterlist.Forall(list,b.Add){return no,false};return b.Result(),true
 }
 r:=scope;if !sourcewriterlist.Forall(list,func(v string)bool{var k bool;r,k=r.Add(v);return k}){return no,false};return r,true
}
func sourceSanitizerScopeUnion(a,b scalachamp.Set[string],ops *scalachamp.Ops[string])(scalachamp.Set[string],bool){
 var no scalachamp.Set[string]
 if !a.SourceOpsMatches(ops)||!b.SourceOpsMatches(ops)||a.Factory()!=scalachamp.SetFactory{return no,false}
 if a.Len()==0{
    if b.Len()==0{return scalachamp.Empty(ops,scalachamp.SetFactory)}
    builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!b.Each(builder.Add){return no,false};return builder.Result(),true
 }
 r:=a;if !b.Each(func(v string)bool{var k bool;r,k=r.Add(v);return k}){return no,false};return r,true
}
func sourceSanitizerEmptyRenaming(ops *scalachamp.Ops[string])(scalachamp.Map[string,string],bool){
 v,k:=scalachamp.NewMapOps(ops,func(a,b string)(bool,bool){return false,false});if !k{return scalachamp.Map[string,string]{},false}
 return scalachamp.EmptyMap(v,scalachamp.SmallMapFactory)
}
func sourceSanitizerInitialContext(e Exp,replacements scalachamp.Map[string,Exp],scope scalachamp.Set[string])(*sourceSanitizerContext,bool){
 ops,k:=replacements.SourceKeyOps();if !k||!scope.SourceOpsMatches(ops)||!sourcePureFunctionNodeOwned(e){return nil,false}
 values,k:=sourcewriterlist.SourceMapValuesToList(replacements);if !k{return nil,false}
 all:=sourcewriterlist.Cons(e,values)
 free,k:=sourcewriterlist.FlatMapListSetQualified(all,func(exp Exp)(scalachamp.Set[string],bool){
    var no scalachamp.Set[string]
    variables,k:=sourceTerminationFreeVariables(exp);if !k{return no,false}
    // Actual Set.map(_.name) retains concrete receiver factory.
    if variables.Len()==0&&variables.Factory()==scalachamp.SetFactory{return scalachamp.Empty(ops,scalachamp.SetFactory)}
    b,k:=scalachamp.NewBuilder(ops,variables.Factory());if !k{return no,false}
    if !variables.Each(func(v AbstractLocalVar)bool{return b.Add(v.Name())}){return no,false};return b.Result(),true
 });if !k{return nil,false}
 enlarged,k:=sourceSanitizerScopeAppendList(scope,free,ops);if !k{return nil,false}
 renaming,k:=sourceSanitizerEmptyRenaming(ops);if !k{return nil,false}
 return &sourceSanitizerContext{enlarged,replacements,renaming,ops},true
}
func sourceSanitizerBoundNames(binder Scope,ops *scalachamp.Ops[string])(scalachamp.Set[string],bool){
 var no scalachamp.Set[string]
 fields,k:=sourceProgramScopeDeclarations(binder);if !k{return no,false}
 // Original concrete scopedDecls.collect case LocalVarDecl=>name,
 // complete result before independent toSet builder.
 var result SourceDomainSeq[string]
 if fields.list.Known(){
    v:=sourcewriterlist.Collect(fields.list,func(d Declaration)(string,bool){if a,k:=d.(*LocalVarDecl);k{return a.Name(),true};return "",false});result=SourceDomainSeqList(v)
 }else{
    var v []string
    for i:=0;i<fields.vector.Len();i++{if a,k:=fields.vector.At(i).(*LocalVarDecl);k{v=append(v,a.Name())}}
    r,k:=sourcewritervec.BuildFrom(fields.vector,v);if !k{return no,false};result=SourceDomainSeqVector(r)
 }
 if result.IsEmpty(){return scalachamp.Empty(ops,scalachamp.SetFactory)}
 b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!sourceLibrarySeqForall(result,b.Add){return no,false};return b.Result(),true
}
type sourceSanitizerRenamingPair struct{old,fresh string}
func sourceSanitizerCalculate(e Exp,c *sourceSanitizerContext)(*sourceSanitizerContext,bool){
 if c==nil||!c.scope.SourceOpsMatches(c.ops)||!sourcePureFunctionNodeOwned(e){return nil,false}
 binder,k:=e.(Scope);if !k{return c,true}
 scope,renaming:=c.scope,c.renaming
 bounds,k:=sourceSanitizerBoundNames(binder,c.ops);if !k{return nil,false}
 // Original scope & bounds selected filter and actual compact union.
 intersection,k:=scope.Filter(bounds.Contains,false);if !k{return nil,false}
 scope,k=sourceSanitizerScopeUnion(scope,bounds,c.ops);if !k{return nil,false}
 if !intersection.Each(func(name string)bool{
    fresh,k:=sourceSanitizerFresh(name,scope);if !k{return false}
    pair:=&sourceSanitizerRenamingPair{name,fresh};renaming,k=renaming.Updated(pair.old,pair.fresh);if !k{return false}
    scope,k=scope.Add(fresh);return k
 }){return nil,false}
 remaining,k:=c.replacements.RemoveAllCompactKeys(bounds);if !k{return nil,false}
 empty,k:=scalachamp.SourceMapKeySetIntersectionEmpty(remaining,renaming);if !k||!empty{return nil,false}
 return &sourceSanitizerContext{scope,remaining,renaming,c.ops},true
}
func sourceSanitizerReplacementContext(n Exp,c *sourceSanitizerContext)(*sourceSanitizerContext,bool){
 ops,k:=c.replacements.SourceMapOps();if !k{return nil,false}
 replacements,k:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory);if !k{return nil,false}
 renaming,k:=sourceSanitizerEmptyRenaming(c.ops);if !k{return nil,false}
 copied:=&sourceSanitizerContext{c.scope,replacements,renaming,c.ops}
 return sourceSanitizerCalculate(n,copied)
}
