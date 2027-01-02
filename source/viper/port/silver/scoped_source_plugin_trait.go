// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilverPlugin.scala29–31,92–96 selected inherited state.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourcePluginTraitOwner struct{
 self SilverPlugin
 base *SilverPluginBase
 errors sourcewriterlist.List[AbstractError]
}
func sourcePluginBaseOf(p SilverPlugin)*SilverPluginBase{
 switch x:=p.(type){
 case *AdtPlugin:if x!=nil{return &x.SilverPluginBase}
 case *TerminationPlugin:if x!=nil{return &x.SilverPluginBase}
 case *PredicateInstancePlugin:if x!=nil{return &x.SilverPluginBase}
 case *RefutePlugin:if x!=nil{return &x.SilverPluginBase}
 };return nil
}
// Called only from a qualified original constructor before derived eager fields.
func sourceInitPluginTrait(p SilverPlugin)bool{
 b:=sourcePluginBaseOf(p);if b==nil||b.Self()!=p||b.sourceTrait!=nil||b._errors!=nil{return false}
 errors:=sourcewriterlist.Nil[AbstractError]()
 b._errors=errors.Values()
 b.sourceTrait=&sourcePluginTraitOwner{p,b,errors}
 return true
}
func sourcePluginTraitFields(b *SilverPluginBase)(*sourcePluginTraitOwner,bool){
 if b==nil||b.sourceTrait==nil{return nil,false}
 o:=b.sourceTrait
 if o.base!=b||sourcePluginBaseOf(o.self)!=b||b.Self()!=o.self||!sourceProgramListMatches(o.errors,b._errors){return nil,false}
 return o,true
}
func sourcePluginErrors(p SilverPlugin)(sourcewriterlist.List[AbstractError],bool){
 o,known:=sourcePluginTraitFields(sourcePluginBaseOf(p));if !known{return sourcewriterlist.List[AbstractError]{},false};return o.errors,true
}
// Original reportError selected source callback: actual error equality
// before independently demanded left and right positions, ordered exists,
// then original :+= only when no matching element. Error/position laws
// must be bound by the actual caller, not inferred from native projection.
func sourcePluginReportError(p SilverPlugin,e AbstractError,equal func(AbstractError,AbstractError)(bool,bool),posEqual func(Position,Position)(bool,bool))bool{
 o,known:=sourcePluginTraitFields(sourcePluginBaseOf(p));if !known||e==nil||equal==nil||posEqual==nil{return false}
 found:=false
 for rest:=o.errors;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
  a:=sourcewriterlist.Head(rest)
  same,known:=equal(a,e);if !known{return false};if !same{continue}
  same,known=posEqual(a.Pos(),e.Pos());if !known{return false}
  if same{found=true;break}
 }
 if !found{o.errors=sourcewriterlist.AppendOne(o.errors,e);o.base._errors=o.errors.Values()}
 return true
}
