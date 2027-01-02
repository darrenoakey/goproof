// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala47–64/99–104/863 actual selected TypeChecker
// original state and source FastMessaging diagnostics.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
type sourceTypeCheckerOwner struct{
    self *TypeChecker
    names *NameAnalyser
    permBan sourceoption.Option[string]
    messages sourcewriterlist.List[*FastMessage]
}
func newSourceTypeChecker(names *NameAnalyser)(*TypeChecker,bool){
    if _,k:=sourceNameAnalyserFields(names);!k{return nil,false}
    x:=&TypeChecker{names:names,permBan:rt.None[string]()}
    x.self=x
    // Original null curMember/curFunction, false resultAllowed, then
    // actual canonical None permBan, false warn and Nil messages.
    x.sourceChecker=&sourceTypeCheckerOwner{x,names,sourceoption.None[string](),sourcewriterlist.Nil[*FastMessage]()}
    return x,true
}
func sourceTypeCheckerFields(x *TypeChecker)(*sourceTypeCheckerOwner,bool){
    if x==nil||x.self!=x||x.sourceChecker==nil{return nil,false}
    o:=x.sourceChecker
    if o.self!=x||o.names!=x.names||!o.permBan.Known()||o.permBan.IsEmpty()!=x.permBan.IsEmpty()||!sourceProgramListMatches(o.messages,x.messages){return nil,false}
    if !o.permBan.IsEmpty(){
        s:=o.permBan.Get()
        if !utf8.ValidString(s)||s!=x.permBan.Get(){return nil,false}
    }
    if _,k:=sourceNameAnalyserFields(x.names);!k{return nil,false}
    return o,true
}
func sourceTypeCheckerSetPermBan(x *TypeChecker,v sourceoption.Option[string])bool{
    o,k:=sourceTypeCheckerFields(x);if !k||!v.Known(){return false}
    if !v.IsEmpty()&&!utf8.ValidString(v.Get()){return false}
    o.permBan=v
    x.permBan=sourcePDelimitedProjection(v)
    return true
}
func sourceTypeCheckerSuccess(x *TypeChecker)(bool,bool){
    o,k:=sourceTypeCheckerFields(x);if !k{return false,false}
    return o.messages.IsEmpty()||sourcewriterlist.Forall(o.messages,func(m *FastMessage)bool{return !m.Error()}),true
}
func sourceTypeCheckerRecord(x *TypeChecker,node PNode,label func()(string,bool))bool{
    return sourceTypeCheckerRecordWithSeverity(x,node,label,true)
}
func sourceTypeCheckerRecordWithSeverity(x *TypeChecker,node PNode,label func()(string,bool),isError bool)bool{
    o,k:=sourceTypeCheckerFields(x);if !k||!sourcePNodeOwned(node)||label==nil{return false}
    // Original messages +=+ captures left before eager label.
    old:=o.messages
    text,k:=label();if !k||!utf8.ValidString(text){return false}
    // FastMessaging.message actual errorPosition only on selected
    // default true cond, then fresh FastMessage and Vector singleton.
    actualPos,known:=sourcePNodeErrorPosition(node);if !known{return false}
    pos,ok:=actualPos.(*SourcePosition);if !ok||pos==nil{return false}
    msg:=NewFastMessage(text,pos,isError)
    v,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*FastMessage](),[]*FastMessage{msg});if !k{return false}
    o.messages=sourcewriterlist.AppendVector(old,v);x.messages=o.messages.Values()
    return true
}
func sourceTypeCheckerEnsure(x *TypeChecker,cond bool,node PNode,label string)bool{
    if _,k:=sourceTypeCheckerFields(x);!k{return false}
    if cond{return true}
    return sourceTypeCheckerRecord(x,node,func()(string,bool){return label,true})
}
func sourceTypeCheckerCheckMember(x *TypeChecker,m PScope,check func()bool)bool{
    if _,k:=sourceTypeCheckerFields(x);!k||!sourcePNodeOwned(m)||check==nil{return false}
    old:=x.curMember;x.curMember=m
    // Original restores only after normal callback completion,
    // not try/finally; unknown is technical termination.
    if !check(){return false}
    x.curMember=old
    return true
}
