// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala607–616 actual parsed DomainFunc List of AnyLocalVarDecl,
// optional interpretation and eager filter/cast scoped declarations.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourceParsedDomainFuncArg interface{AnyLocalVarDecl;Node}
func sourceParsedDomainFuncArgOwned(a sourceParsedDomainFuncArg)bool{
 switch x:=a.(type){case *LocalVarDecl:return x!=nil&&x.Self()==x;case *UnnamedLocalVarDecl:return x!=nil&&x.Self()==x;default:return false}
}
func sourceParsedDomainFuncInterpretationMatches(a rt.Option[string],b sourceoption.Option[string])bool{
 if !b.Known()||a.IsEmpty()!=b.IsEmpty(){return false}
 if a.IsEmpty(){return true}
 same,known:=SourceCauseStringEqual(a.Get(),b.Get());return known&&same
}
func NewScopedSourceParsedDomainFunc(name string,args sourcewriterlist.List[sourceParsedDomainFuncArg],typ Type,unique bool,interp sourceoption.Option[string],pos Position,info Info,domainName string,errT ErrorTrafo)(*DomainFunc,bool){
 if !args.Known()||!sourcePureFunctionNodeOwned(typ)||!interp.Known()||!sourcewriterlist.Forall(args,sourceParsedDomainFuncArgOwned){return nil,false}
 projected:=rt.None[string]();if interp.IsDefined(){projected=rt.Some(interp.Get())}
 widened,known:=sourcewriterlist.CovariantView[sourceParsedDomainFuncArg,AnyLocalVarDecl](args);if !known{return nil,false}
 x:=&DomainFunc{name:name,formalArgs:widened.Values(),typ:typ,unique:unique,interpretation:projected,domainName:domainName}
 x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x)
 // Original val scopedDecls=formalArgs.filter(_.isInstanceOf[LocalVarDecl]).asInstanceOf[Seq[LocalVarDecl]]
 filtered:=sourcewriterlist.Filter(args,func(a sourceParsedDomainFuncArg)bool{_,ok:=a.(*LocalVarDecl);return ok})
 named,known:=sourcewriterlist.NarrowView[sourceParsedDomainFuncArg,*LocalVarDecl](filtered);if !known{return nil,false}
 scope,known:=sourcewriterlist.CovariantView[*LocalVarDecl,Declaration](named);if !known{return nil,false}
 x.scopedDecls=scope.Values()
 x.sourceDomainFunc=&scopedSourceDomainFuncOwner{self:x,name:name,domainName:domainName,typ:typ,parsed:true,parsedArgs:args,unique:unique,listScope:scope,interpretation:interp}
 return x,scopedSourceDomainFuncKnown(x)
}
func sourceParsedDomainFuncKnown(x *DomainFunc,o *scopedSourceDomainFuncOwner)bool{
 if o.vector||o.arguments.Known()||o.scope.Known()||o.listArgs.Known()||!o.parsedArgs.Known()||!o.listScope.Known()||!sourceParsedDomainFuncInterpretationMatches(x.interpretation,o.interpretation)||!sourceProgramListMatches(o.listScope,x.scopedDecls){return false}
 widened,known:=sourcewriterlist.CovariantView[sourceParsedDomainFuncArg,AnyLocalVarDecl](o.parsedArgs);if !known||!sourceProgramListMatches(widened,x.formalArgs){return false}
 i:=0;known=true
 o.parsedArgs.Each(func(a sourceParsedDomainFuncArg){
    if !sourceParsedDomainFuncArgOwned(a){known=false;return}
    if n,ok:=a.(*LocalVarDecl);ok{if i>=len(x.scopedDecls)||x.scopedDecls[i]!=Declaration(n){known=false};i++}
 })
 return known&&i==len(x.scopedDecls)
}
