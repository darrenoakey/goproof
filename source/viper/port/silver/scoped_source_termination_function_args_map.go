// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala219–220 formal map, Ast.scala160–163 replace.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceFunctionSubstitutionPair struct{key *LocalVar;value Exp}
func sourceFunctionArgumentPairs(keys SourceDomainSeq[*LocalVar],args SourceDomainSeq[Exp])(SourceDomainSeq[*sourceFunctionSubstitutionPair],bool){
 var no SourceDomainSeq[*sourceFunctionSubstitutionPair]
 if !keys.known()||!args.known(){return no,false}
 pair:=func(a *LocalVar,b Exp)*sourceFunctionSubstitutionPair{return &sourceFunctionSubstitutionPair{a,b}}
 if keys.list.Known(){
    if args.list.Known(){return SourceDomainSeqList(sourcewriterlist.ZipWith(keys.list,args.list,pair)),true}
    r,k:=sourcewriterlist.ZipWithVector(keys.list,args.vector,pair);return SourceDomainSeqList(r),k
 }
 var results []*sourceFunctionSubstitutionPair
 if args.list.Known(){
    t:=args.list
    for i:=0;i<keys.vector.Len()&&!t.IsEmpty();i++{v:=keys.vector.At(i);arg:=sourcewriterlist.Head(t);t=sourcewriterlist.DropOne(t);results=append(results,pair(v,arg))}
 }else{
    n:=keys.vector.Len();if args.vector.Len()<n{n=args.vector.Len()}
    for i:=0;i<n;i++{results=append(results,pair(keys.vector.At(i),args.vector.At(i)))}
 }
 r,k:=sourcewritervec.BuildFrom(keys.vector,results);return SourceDomainSeqVector(r),k
}
func sourceFunctionArgumentsMap(callee *Function,args SourceDomainSeq[Exp])(scalachamp.Map[*LocalVar,Exp],bool){
 var no scalachamp.Map[*LocalVar,Exp]
 formals,k:=sourceProgramFunctionFormalArgs(callee);if !k{return no,false}
 // Actual full formalArgs.map(_.localVar) before shorter strict zip.
 keys,k:=sourceLibrarySeqMap(formals,func(d *LocalVarDecl)(*LocalVar,bool){
    if d==nil||d.Self()!=d{return nil,false};v:=d.LocalVar();return v,sourcePureFunctionNodeOwned(v)&&SourceLocalVarAdmitted(v)
 });if !k{return no,false}
 pairs,k:=sourceFunctionArgumentPairs(keys,args);if !k{return no,false}
 return sourceTerminationArgumentMapFromPairs(pairs)
}
func sourceTerminationArgumentMapFromPairs(pairs SourceDomainSeq[*sourceFunctionSubstitutionPair])(scalachamp.Map[*LocalVar,Exp],bool){
 var no scalachamp.Map[*LocalVar,Exp]
 if !pairs.known(){return no,false}
 // Actual Map.apply pairs as varargs then immutable.Map.from; empty
 // collection returns canonical Map0 before builder allocation.
 keyOps,k:=scalachamp.NewOps(
    func(v *LocalVar)(uint32,bool){if !sourcePureFunctionNodeOwned(v)||!SourceLocalVarAdmitted(v){return 0,false};return SourceLocalVarHash(v)},
    func(a,b *LocalVar)(bool,bool){if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b)||!SourceLocalVarAdmitted(a)||!SourceLocalVarAdmitted(b){return false,false};return SourceLocalVarEqual(a,b)},
    func(a,b *LocalVar)(bool,bool){if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false};return SourceLocalVarSame(a,b)},
 );if !k{return no,false}
 ops,k:=scalachamp.NewMapOps(keyOps,func(a,b Exp)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)});if !k{return no,false}
 if pairs.IsEmpty(){return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
 builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
 if !sourceLibrarySeqForall(pairs,func(p *sourceFunctionSubstitutionPair)bool{return p!=nil&&sourcePureFunctionNodeOwned(p.value)&&builder.Add(p.key,p.value)}){return no,false}
 return builder.Result(),true
}
func sourceTerminationReplaceArguments(e Exp,m scalachamp.Map[*LocalVar,Exp])(Exp,bool){
 if !sourcePermissionNodeProductAdmitted(e)||!m.Valid(){return nil,false}
 if m.Len()==0{return e,true}
 rule:=sourcePermissionTransformRule{
    defined:func(n Node)(bool,bool){v,k:=n.(*LocalVar);if !k{return false,true};return m.Contains(v)},
    apply:func(n Node)(Node,bool){
       v,k:=n.(*LocalVar);if !k{return nil,false}
       matched,k:=m.Contains(v);if !k||!matched{return nil,false}
       result,k:=m.ApplyQualified(v);return result,k
    },
 }
 r,k:=sourcePermissionRootTransform(e,rule,false);if !k{return nil,false};v,k:=r.(Exp);return v,k
}
