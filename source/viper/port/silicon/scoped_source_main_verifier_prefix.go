// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultMainVerifier.scala189–233 selected preamble prefix.
package silicon
import("strings";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver")
type sourceMainVerifierPrefixEffects struct{
 self *sourceMainVerifierPrefixEffects
 verifier DefaultMainVerifier
 config *Config
 reporter func(DefaultMainVerifier)(silver.Reporter,bool)
 simpleName func(silver.QuantifiedExp)(string,bool)
 report func(silver.Reporter,silver.Message)bool
 conditionalizePermissions func(*Config)(bool,bool)
 printTranslatedProgram func(*Config)(bool,bool)
 predSnapGenerator func(DefaultMainVerifier)(*PredicateSnapGenerator,bool)
 setupPredSnap func(*PredicateSnapGenerator,*silver.Program)bool
 allProvers func(DefaultMainVerifier)(AllProvers,bool)
 comments *sourceAllProversCommentEffects
 newDateFormat func(string)(any,bool)
 currentMillis func()(int64,bool)
 formatDate func(any,int64)(string,bool)
 siliconVersion func()(string,bool)
 uniqueId func(DefaultMainVerifier)(string,bool)
 emitStaticPreamble func(DefaultMainVerifier,AllProvers)bool
}
func(w *sourceMainVerifierPrefixEffects)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&v!=nil&&w.verifier==v&&w.config!=nil&&w.reporter!=nil&&w.simpleName!=nil&&w.report!=nil&&w.conditionalizePermissions!=nil&&w.printTranslatedProgram!=nil&&w.predSnapGenerator!=nil&&w.setupPredSnap!=nil&&w.allProvers!=nil&&w.comments.known(v)&&w.newDateFormat!=nil&&w.currentMillis!=nil&&w.formatDate!=nil&&w.siliconVersion!=nil&&w.uniqueId!=nil&&w.emitStaticPreamble!=nil}
func sourceMainVerifierPreparePreamble(v DefaultMainVerifier,original *silver.Program,inputFile sourceoption.Option[string],w *sourceMainVerifierPrefixEffects)(*silver.Program,bool){
 if !w.known(v)||!inputFile.Known(){return nil,false}
 program,k:=silver.ScopedSourceSiliconAutoTriggerProgram(original,func()(silver.Reporter,bool){return w.reporter(v)},w.simpleName,w.report);if !k{return nil,false}
 // Original optional conditional rewrite and printing guards. Both
 // true branches have separate actual source work and remain held.
 conditional,k:=w.conditionalizePermissions(w.config);if !k||conditional{return nil,false}
 printProgram,k:=w.printTranslatedProgram(w.config);if !k||printProgram{return nil,false}
 predSnap,k:=w.predSnapGenerator(v);if !k||predSnap==nil||!w.setupPredSnap(predSnap,program){return nil,false}
 // Each original allProvers receiver demanded independently; actual
 // content stays by-name, lazy evaluation inside source AllProvers.
 comment:=func(content func()(string,bool))bool{
  receiver,k:=w.allProvers(v);return k&&receiver!=nil&&sourceAllProversComment(receiver,content,w.comments)
 }
 if !comment(func()(string,bool){
  formatter,k:=w.newDateFormat("yyyy-MM-dd HH:mm:ss");if !k||formatter==nil{return "",false}
  time,k:=w.currentMillis();if !k{return "",false};date,k:=w.formatDate(formatter,time);return "Started: "+date,k
 }){return nil,false}
 if !comment(func()(string,bool){version,k:=w.siliconVersion();return "Silicon.version: "+version,k}){return nil,false}
 if !comment(func()(string,bool){file:="<unknown>";if inputFile.IsDefined(){file=inputFile.Get()};return "Input file: "+file,true}){return nil,false}
 if !comment(func()(string,bool){id,k:=w.uniqueId(v);return "Verifier id: "+id,k}){return nil,false}
 if !comment(func()(string,bool){return strings.Repeat("-",60),true}){return nil,false}
 if !comment(func()(string,bool){return "Begin preamble",true}){return nil,false}
 if !comment(func()(string,bool){return strings.Repeat("/",10)+" Static preamble",true}){return nil,false}
 receiver,k:=w.allProvers(v);if !k||receiver==nil||!w.emitStaticPreamble(v,receiver){return nil,false}
 // Original independent analyzeProgramAndEmitPreambleContributions
 // and all subsequent backend consumers remain separate source work.
 return program,true
}
