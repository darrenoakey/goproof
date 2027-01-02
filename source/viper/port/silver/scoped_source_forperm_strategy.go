// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ForPerm first-list vars/resource/body, Rewritable
// original lazy Children, typed metadata recreation and Strategy.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceForPermReadChildren(x *ForPerm)(*sourceForPermOwner,bool){
    o,k:=sourceForPermFields(x);if !k{return nil,false}
    c:=x.Children()
    if len(c)!=3||!sourceProgramMetadataSlot(c[0],x.variables,o.vars){return nil,false}
    resource,ok:=c[1].(ResourceAccess);if !ok||resource!=o.resource{return nil,false}
    body,ok:=c[2].(Exp);if !ok||body!=o.body{return nil,false}
    return o,true
}
func sourceForPermConstruct(vars sourcewriterlist.List[*LocalVarDecl],resource ResourceAccess,body Exp,second []any)(*ForPerm,bool){
    if len(second)!=3{return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
    return newSourceForPerm(vars,resource,body,pos,info,trafo)
}
func sourceForPermWithMeta(x *ForPerm,second []any)(*ForPerm,bool){
    o,k:=sourceForPermReadChildren(x);if !k{return nil,false}
    return sourceForPermConstruct(o.vars,o.resource,o.body,second)
}
func sourceRewriteForPermChildren(x *ForPerm,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*ForPerm,bool){
    o,k:=sourceForPermReadChildren(x);if !k||rewrite==nil||equal==nil{return nil,false}
    vars,k:=sourcewriterlist.MapQualified(o.vars,func(v *LocalVarDecl)(*LocalVarDecl,bool){
        mapped,k:=rewrite(v);if !k{return nil,false}
        d,ok:=mapped.(*LocalVarDecl);return d,ok&&d!=nil&&d.Self()==d
    });if !k{return nil,false}
    r,k:=rewrite(o.resource);if !k{return nil,false}
    resource,ok:=r.(ResourceAccess);if !ok||!sourcePureFunctionNodeOwned(resource){return nil,false}
    e,k:=rewrite(o.body);if !k{return nil,false}
    body,ok:=e.(Exp);if !ok||!sourcePureFunctionNodeOwned(body){return nil,false}
    // Original complete child map, then repeated lazy Children with
    // independent original left-first slot comparisons.
    c:=x.Children()
    if len(c)!=3||!sourceProgramMetadataSlot(c[0],x.variables,o.vars){return nil,false}
    same,k:=sourceParsedListEqual(o.vars,vars,equal);if !k{return nil,false}
    if same{
        prior,ok:=c[1].(ResourceAccess);if !ok||prior!=o.resource{return nil,false}
        same,k=equal(prior,resource);if !k{return nil,false}
    }
    if same{
        prior,ok:=c[2].(Exp);if !ok||prior!=o.body{return nil,false}
        same,k=equal(prior,body);if !k{return nil,false}
    }
    if same{return x,true}
    // Actual changed constructor mirror before independent metadata.
    _=RewritableObj.primaryConstructors(x)
    return sourceForPermConstruct(vars,resource,body,x.GetMetadata())
}
