// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected DomainFunc first-list formalArgs Vector or default
// Seq.empty Nil, interpretation None, original eager filter/cast scope.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type scopedSourceDomainFuncOwner struct{
    self *DomainFunc
    name,domainName string
    typ Type
    vector bool
    parsed bool
    parsedArgs sourcewriterlist.List[sourceParsedDomainFuncArg]
    unique bool
    arguments sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
    scope sourcewritervec.SourceWriterEffectVector[Declaration]
    listArgs sourcewriterlist.List[*LocalVarDecl]
    listScope sourcewriterlist.List[Declaration]
    interpretation sourceoption.Option[string]
    check sourcewriterlist.List[*ConsistencyError]
}
func ScopedSourceDomainFuncMarked(x *DomainFunc)bool{return x!=nil&&x.sourceDomainFunc!=nil}
func NewScopedSourceDomainFuncVector(name string,args sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],typ Type,pos Position,info Info,domainName string,errT ErrorTrafo)(*DomainFunc,bool){
    if !args.Known()||!sourcePureFunctionNodeOwned(typ){return nil,false}
    interpretation:=sourceoption.None[string]()
    for i:=0;i<args.Len();i++{a:=args.At(i);if a==nil||a.Self()!=a{return nil,false}}
    widened,known:=sourcewritervec.CovariantView[*LocalVarDecl,AnyLocalVarDecl](args);if !known{return nil,false}
    x:=&DomainFunc{name:name,formalArgs:widened.Values(),typ:typ,unique:false,interpretation:rt.None[string](),domainName:domainName}
    x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x)
    // Original filter(all actual LocalVarDecl) on Vector0/1 returns
    // receiver; BigVector filter's builder creates fresh positive Vec.
    filtered:=args
    if args.Len()>32{filtered,known=sourcewritervec.BuildFrom(args,args.Values());if !known{return nil,false}}
    scope,known:=sourcewritervec.CovariantView[*LocalVarDecl,Declaration](filtered);if !known{return nil,false}
    x.scopedDecls=scope.Values()
    x.sourceDomainFunc=&scopedSourceDomainFuncOwner{self:x,name:name,domainName:domainName,typ:typ,vector:true,arguments:args,scope:scope,interpretation:interpretation}
    return x,scopedSourceDomainFuncKnown(x)
}
func NewScopedSourceDefaultDomainFunc(name string,typ Type,pos Position,info Info,domainName string,errT ErrorTrafo)(*DomainFunc,bool){
    return NewScopedSourceDomainFuncList(name,sourcewriterlist.Nil[*LocalVarDecl](),typ,false,pos,info,domainName,errT)
}
// Actual ADT constructors use Seq(actual decl) List, and tag constants
// Seq.empty with unique=true; both source List.filter all pass retains
// same actual list. No projection converted into source owner.
func NewScopedSourceDomainFuncList(name string,args sourcewriterlist.List[*LocalVarDecl],typ Type,unique bool,pos Position,info Info,domainName string,errT ErrorTrafo)(*DomainFunc,bool){
    if !args.Known()||!sourcePureFunctionNodeOwned(typ){return nil,false}
    known:=true
    args.Each(func(a *LocalVarDecl){if a==nil||a.Self()!=a{known=false}})
    if !known{return nil,false}
    interp:=sourceoption.None[string]()
    widened,known:=sourcewriterlist.CovariantView[*LocalVarDecl,AnyLocalVarDecl](args);if !known{return nil,false}
    x:=&DomainFunc{name:name,formalArgs:widened.Values(),typ:typ,unique:unique,interpretation:rt.None[string](),domainName:domainName}
    x.pos,x.info,x.errT=pos,info,errT;x.InitSelf(x)
    // Original filter callback performed by closed all-LocalVarDecl
    // admission above; selected List all-pass retains same actual list.
    scope:=sourceProgramList[*LocalVarDecl,Declaration](args)
    x.scopedDecls=scope.Values()
    x.sourceDomainFunc=&scopedSourceDomainFuncOwner{self:x,name:name,domainName:domainName,typ:typ,unique:unique,listArgs:args,listScope:scope,interpretation:interp}
    return x,scopedSourceDomainFuncKnown(x)
}
func scopedSourceDomainFuncKnown(x *DomainFunc)bool{
    if !ScopedSourceDomainFuncMarked(x)||x.Self()!=x{return false}
    o:=x.sourceDomainFunc
    if o.self!=x||o.name!=x.name||o.domainName!=x.domainName||o.typ!=x.typ||!sourcePureFunctionNodeOwned(o.typ)||o.unique!=x.unique||!o.interpretation.Known(){return false}
    if o.parsed{return sourceParsedDomainFuncKnown(x,o)}
    if o.parsedArgs.Known()||!o.interpretation.IsEmpty()||!x.interpretation.IsEmpty(){return false}
    if !o.vector{
        args,known:=sourcewriterlist.CovariantView[*LocalVarDecl,AnyLocalVarDecl](o.listArgs);if !known{return false}
        owned:=true
        o.listArgs.Each(func(a *LocalVarDecl){if a==nil||a.Self()!=a{owned=false}})
        if !owned{return false}
        same,known:=sourcewriterlist.Same(o.listArgs,o.listScope)
        return known&&same&&sourceProgramListMatches(args,x.formalArgs)&&sourceProgramListMatches(o.listScope,x.scopedDecls)
    }
    if !o.arguments.Known()||!o.scope.Known()||o.arguments.Len()!=len(x.formalArgs)||o.scope.Len()!=len(x.scopedDecls)||o.arguments.Len()!=o.scope.Len(){return false}
    same,known:=sourcewritervec.Same(o.arguments,o.scope)
    if !known||(same!=(o.arguments.Len()<=32)){return false}
    for i,n:=range x.formalArgs{a:=o.arguments.At(i);if a==nil||a.Self()!=a||AnyLocalVarDecl(a)!=n||Declaration(a)!=o.scope.At(i)||o.scope.At(i)!=x.scopedDecls[i]{return false}}
    return true
}
func sourceDomainFuncNodes(x *DomainFunc)[]Node{
    if !scopedSourceDomainFuncKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunc Nodes"})}
    o:=x.sourceDomainFunc
    singleton:=sourcewriterlist.Cons[Node](x.typ,sourcewriterlist.Nil[Node]())
    if o.parsed{return sourcewriterlist.Concat(sourceProgramList[sourceParsedDomainFuncArg,Node](o.parsedArgs),singleton).Values()}
    if !o.vector{return sourcewriterlist.Concat(sourceProgramList[*LocalVarDecl,Node](o.listArgs),singleton).Values()}
    args,known:=sourcewritervec.CovariantView[*LocalVarDecl,Node](o.arguments);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source DomainFunc Nodes covariance"})}
    result,known:=sourcewritervec.BuildFrom(args,append(args.Values(),singleton.Values()...))
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"source DomainFunc Nodes typed append"})}
    return result.Values()
}

// Actual Program.scala610 check on same original lazy cell. Unique
// short-circuits before source formalArgs.nonEmpty, result List retained.
func scopedSourceDomainFuncCheck(x *DomainFunc)[]*ConsistencyError{
    if !scopedSourceDomainFuncKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunc check owner"})}
    o:=x.sourceDomainFunc
    result,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        var nonEmpty bool
        if o.unique{
            if o.parsed{nonEmpty=!o.parsedArgs.IsEmpty()}else if o.vector{nonEmpty=o.arguments.Len()!=0}else{nonEmpty=!o.listArgs.IsEmpty()}
        }
        if nonEmpty{o.check=sourcewriterlist.Literal(NewConsistencyError("Only constants, i.e. nullary domain functions can be unique.",x.pos))}else{o.check=sourcewriterlist.Nil[*ConsistencyError]()}
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunc check cache"})};return result
}
// Rewritable.withMeta original constructor lookup already captured by
// caller; the unchanged lazy first-list fields carry actual Vec/List and
// canonical None. The selected typed constructor performs original eager
// scope filter exactly once; generic WithChildren remains technical.
func scopedSourceDomainFuncWithMeta(x *DomainFunc,second []any)(*DomainFunc,bool){
    if !scopedSourceDomainFuncKnown(x)||len(second)!=4{return nil,false}
    o:=x.sourceDomainFunc;children:=x.Children()
    if len(children)!=5{return nil,false}
    name,ok:=children[0].(string);if !ok||name!=o.name{return nil,false}
    args,ok:=children[1].([]AnyLocalVarDecl);if !ok||len(args)!=len(x.formalArgs)||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.formalArgs).Pointer(){return nil,false}
    if o.parsed{actual,known:=sourcewriterlist.CovariantView[sourceParsedDomainFuncArg,AnyLocalVarDecl](o.parsedArgs);if !known||!sourceProgramListMatches(actual,args){return nil,false}
    }else if o.vector{
        for i,a:=range args{if a!=AnyLocalVarDecl(o.arguments.At(i)){return nil,false}}
    }else{
        actual,known:=sourcewriterlist.CovariantView[*LocalVarDecl,AnyLocalVarDecl](o.listArgs)
        if !known||!sourceProgramListMatches(actual,args){return nil,false}
    }
    typ,ok:=children[2].(Type);if !ok||typ!=o.typ{return nil,false}
    unique,ok:=children[3].(bool);if !ok||unique!=o.unique{return nil,false}
    interp,ok:=children[4].(rt.Option[string]);if !ok||!sourceParsedDomainFuncInterpretationMatches(interp,o.interpretation){return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    domainName,ok:=second[2].(string);if !ok||domainName!=o.domainName{return nil,false}
    trafo,ok:=second[3].(ErrorTrafo);if !ok{return nil,false}
    if o.parsed{return NewScopedSourceParsedDomainFunc(name,o.parsedArgs,typ,unique,o.interpretation,pos,info,domainName,trafo)}
    if o.vector{return NewScopedSourceDomainFuncVector(name,o.arguments,typ,pos,info,domainName,trafo)}
    return NewScopedSourceDomainFuncList(name,o.listArgs,typ,unique,pos,info,domainName,trafo)
}
