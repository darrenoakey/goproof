// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original AdtPlugin, TerminationPlugin, RefutePlugin constructors,
// selected initial null config only. Actual plugin invocation held.
package silver
import("gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDefaultPluginOwner struct{
 self SilverPlugin
 reporter Reporter
 logger *logging.Logger
 fp *FastParser
 decreases sourcewriterlist.List[PDecreasesClause]
 predicateErrT *ErrTrafo
 pastReflection *sourcePluginReflection
 terminationGraph *sourceTerminationGraphWitness
}
func sourceDefaultPluginFields(p SilverPlugin)(*sourceDefaultPluginOwner,bool){
 if _,known:=sourcePluginErrors(p);!known{return nil,false}
 switch x:=p.(type){
 case *AdtPlugin:
  o:=x.sourceDefault;if o!=nil&&o.self==p&&o.fp==x.fp&&o.fp!=nil&&o.fp.sourceParserMode&&x.config==nil{return o,true}
 case *TerminationPlugin:
  o:=x.sourceDefault;if o!=nil&&o.self==p&&o.fp==x.fp&&o.fp!=nil&&o.fp.sourceParserMode&&x.config==nil&&o.reporter==x.reporter&&sourceProgramListMatches(o.decreases,x.decreasesClauses){return o,true}
 case *PredicateInstancePlugin:
  o:=x.sourceDefault;if o!=nil&&o.self==p&&o.fp==x.fp&&o.fp!=nil&&o.fp.sourceParserMode&&o.predicateErrT!=nil&&x.errT==o.predicateErrT{if _,known:=sourceErrTrafoFields(o.predicateErrT);known{return o,true}}
 case *RefutePlugin:
  o:=x.sourceDefault;if o!=nil&&o.self==p&&o.fp==x.fp&&o.fp!=nil&&o.fp.sourceParserMode{return o,true}
 };return nil,false
}
func sourceNewAdtPlugin(reporter Reporter,logger *logging.Logger,fp *FastParser)(*AdtPlugin,bool){
 if fp==nil||!fp.sourceParserMode{return nil,false}
 x:=&AdtPlugin{fp:fp};x.InitSelf(x)
 if !sourceInitPluginTrait(x){return nil,false}
 // Original eager derivesImported=false after inherited trait init.
 x.derivesImported=false
 x.sourceDefault=&sourceDefaultPluginOwner{self:x,reporter:reporter,logger:logger,fp:fp}
 _,known:=sourceDefaultPluginFields(x);return x,known
}
func sourceNewTerminationPlugin(reporter Reporter,logger *logging.Logger,fp *FastParser)(*TerminationPlugin,bool){
 if fp==nil||!fp.sourceParserMode{return nil,false}
 x:=&TerminationPlugin{reporter:reporter,fp:fp};x.InitSelf(x)
 if !sourceInitPluginTrait(x){return nil,false}
 // Original Seq.empty before independent later lazy strategy demands.
 clauses:=sourcewriterlist.Nil[PDecreasesClause]()
 x.decreasesClauses=clauses.Values()
 x.sourceDefault=&sourceDefaultPluginOwner{self:x,reporter:reporter,logger:logger,fp:fp,decreases:clauses}
 _,known:=sourceDefaultPluginFields(x);return x,known
}
func sourceNewRefutePlugin(reporter Reporter,logger *logging.Logger,fp *FastParser)(*RefutePlugin,bool){
 if fp==nil||!fp.sourceParserMode{return nil,false}
 x:=&RefutePlugin{fp:fp};x.InitSelf(x)
 if !sourceInitPluginTrait(x){return nil,false}
 x.sourceDefault=&sourceDefaultPluginOwner{self:x,reporter:reporter,logger:logger,fp:fp}
 _,known:=sourceDefaultPluginFields(x);return x,known
}
