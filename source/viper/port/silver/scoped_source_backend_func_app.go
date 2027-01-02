// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala433–446 actual BackendFuncApp primary name and
// source List args, second-list type/interpretation and same Check lazy.
package silver
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
type sourceBackendAppOwner struct{
    self *BackendFuncApp
    name,interpretation string
    args sourcewriterlist.List[Exp]
    typ Type
    check sourcewriterlist.List[*ConsistencyError]
}
func sourceBackendAppMarked(x *BackendFuncApp)bool{return x!=nil&&x.sourceBackendApp!=nil}
func sourceNewBackendApp(name string,args sourcewriterlist.List[Exp],p Position,i Info,typ Type,interp string,t ErrorTrafo)(*BackendFuncApp,bool){
    if !scopedSourceFuncAppListInputs(args,typ){return nil,false}
    x:=NewBackendFuncApp(name,args.Values(),p,i,typ,interp,t)
    x.sourceBackendApp=&sourceBackendAppOwner{self:x,name:name,args:args,typ:typ,interpretation:interp}
    _,k:=sourceBackendAppFields(x);return x,k
}
func sourceBackendAppFields(x *BackendFuncApp)(*sourceBackendAppOwner,bool){
    if !sourceBackendAppMarked(x)||x.Self()!=x{return nil,false}
    o:=x.sourceBackendApp
    if o.self!=x||o.name!=x.backendFuncName||o.typ!=x.typ||o.interpretation!=x.interpretation||!scopedSourceFuncAppListInputs(o.args,o.typ)||!sourceProgramListMatches(o.args,x.args){return nil,false}
    return o,true
}
func sourceBackendAppApply(f *DomainFunc,args sourcewriterlist.List[Exp],p Position,i Info,t ErrorTrafo)(*BackendFuncApp,bool){
    if !scopedSourceDomainFuncKnown(f)||!args.Known(){return nil,false}
    // Original companion name then second-list type and interpretation.get.
    name:=f.Name()
    typ:=f.Typ()
    if !f.sourceDomainFunc.interpretation.IsDefined(){return nil,false}
    interp:=f.sourceDomainFunc.interpretation.Get()
    return sourceNewBackendApp(name,args,p,i,typ,interp,t)
}
func sourceBackendAppHash(x *BackendFuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
    o,k:=sourceBackendAppFields(x);if !k||hash==nil{return 0,false}
    name,k:=scalavalue.ScalaUTF16StringHash(o.name);if !k{return 0,false}
    h,k:=sourcewriterlist.Hash(o.args,hash);if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("BackendFuncApp",name,h)
}
func sourceBackendAppEqual(a,b *BackendFuncApp,eq func(Exp,Exp)(bool,bool))(bool,bool){
    x,xk:=sourceBackendAppFields(a);y,yk:=sourceBackendAppFields(b);if !xk||!yk||eq==nil{return false,false}
    if a==b{return true,true}
    same,k:=SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    return sourcewriterlist.Equal(x.args,y.args,eq)
}
func sourceBackendAppNodes(x *BackendFuncApp)(sourcewriterlist.List[Node],bool){
    var no sourcewriterlist.List[Node]
    o,k:=sourceBackendAppFields(x);if !k{return no,false}
    nodes,k:=sourcewriterlist.CovariantView[Exp,Node](o.args);if !k{return no,false}
    return sourcewriterlist.Concat(nodes,sourcewriterlist.Literal[Node](x.Typ())),true
}
func sourceBackendAppCheck(x *BackendFuncApp)[]*ConsistencyError{
    o,k:=sourceBackendAppFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source BackendFuncApp check owner"})}
    value,k:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        result,k:=sourceApplicationPureList(o.args);if !k{return nil,false};o.check=result
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source BackendFuncApp check cache"})}
    return value
}
func sourceBackendAppWithMeta(x *BackendFuncApp,second []any)(*BackendFuncApp,bool){
    o,k:=sourceBackendAppFields(x);if !k||len(second)!=5{return nil,false}
    c:=x.Children();if len(c)!=2{return nil,false}
    name,ok:=c[0].(string);if !ok||name!=o.name||!sourceProgramMetadataSlot(c[1],x.args,o.args){return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    typ,ok:=second[2].(Type);if !ok||typ!=o.typ{return nil,false}
    interp,ok:=second[3].(string);if !ok||interp!=o.interpretation{return nil,false}
    trafo,ok:=second[4].(ErrorTrafo);if !ok{return nil,false}
    return sourceNewBackendApp(name,o.args,pos,info,typ,interp,trafo)
}
func sourceBackendAppTransform(x *BackendFuncApp,next func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(*BackendFuncApp,bool){
    o,k:=sourceBackendAppFields(x);if !k||next==nil||equal==nil{return nil,false}
    c:=x.Children();if len(c)!=2{return nil,false}
    name,ok:=c[0].(string);if !ok||name!=o.name||!sourceProgramMetadataSlot(c[1],x.args,o.args){return nil,false}
    mapped,k:=sourcewriterlist.MapQualified(o.args,next);if !k{return nil,false}
    c=x.Children();if len(c)!=2{return nil,false}
    old,ok:=c[0].(string);if !ok{return nil,false}
    same,k:=SourceCauseStringEqual(old,name);if !k{return nil,false}
    if same{
        if !sourceProgramMetadataSlot(c[1],x.args,o.args){return nil,false}
        same,k=sourcewriterlist.Equal(o.args,mapped,equal);if !k{return nil,false}
    }
    if same{return x,true}
    _=RewritableObj.primaryConstructors(x)
    return sourceNewBackendApp(name,mapped,x.Pos(),x.Info(),x.Typ(),x.Interpretation(),x.ErrT())
}
