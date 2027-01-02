// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1104–1117 actual selected quantifier binder
// substitution List state, distinct Scala null initial state.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceParserBinderSubstitutions struct{
    self *sourceParserBinderSubstitutions
    owner PQuantifier
    mixin *PBinderMixin
    value sourcewriterlist.List[PTypeSubstitution]
    invalid bool
}
func sourceParserBinderMixin(q PQuantifier)(*PBinderMixin,bool){
    if _,known:=sourcePQuantifierFields(q);!known{return nil,false}
    switch x:=q.(type){
    case *PForall:return &x.PBinderMixin,true
    case *PExists:return &x.PBinderMixin,true
    case *PForPerm:return &x.PBinderMixin,true
    default:return nil,false
    }
}
func sourceParserBinderState(q PQuantifier)(*PBinderMixin,bool){
    m,known:=sourceParserBinderMixin(q);if !known{return nil,false}
    o:=m.sourceBinder
    if o==nil{return m,m.null_&&m.typeSubstitutions_==nil}
    return m,o.self==o&&o.owner==q&&o.mixin==m&&!o.invalid&&!m.null_&&sourceProgramListMatches(o.value,m.typeSubstitutions_)
}
func sourceParserBinderSubs(q PQuantifier)(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    m,known:=sourceParserBinderState(q);if !known||m.sourceBinder==nil{return no,false}
    return m.sourceBinder.value,true
}
func sourceParserBinderSetSubs(q PQuantifier,v sourcewriterlist.List[PTypeSubstitution])bool{
    m,known:=sourceParserBinderState(q);if !known||!v.Known(){return false}
    // Actual setter binds original List, native safe projection only.
    if !sourcewriterlist.Forall(v,func(s PTypeSubstitution)bool{_,k:=sourceParserSubProductOf(s);return k}){return false}
    o:=&sourceParserBinderSubstitutions{owner:q,mixin:m,value:v}
    o.self=o
    m.typeSubstitutions_=v.Values();m.null_=false;m.sourceBinder=o
    return true
}
