// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original PredicateInstancePlugin.scala24–29/120–122 selected initial
// null config constructor and source ErrTrafo eager field.
package silver
import "gobra-direct/viper/deps/logging"
// Actual source verifier error owner and concrete constructor callbacks
// are required at PF invocation; construction does not demand them.
type sourcePredicateInstanceErrorWitness struct{
 known func(AbstractVerificationError)bool
 newError func(ErrorNode,ErrorReason,bool)(*PredicateInstanceNoAccess,bool)
}
func sourceNewPredicateInstancePlugin(reporter Reporter,logger *logging.Logger,fp *FastParser,w *sourcePredicateInstanceErrorWitness)(*PredicateInstancePlugin,bool){
 if fp==nil||!fp.sourceParserMode{return nil,false}
 if w==nil{w=&sourcePredicateInstanceErrorWitness{known:sourcePIKnownAbstractError,newError:sourceNewPredicateInstanceNoAccess}}
 x:=&PredicateInstancePlugin{fp:fp};x.InitSelf(x)
 if !sourceInitPluginTrait(x){return nil,false}
 // Original fresh case PF before actual ErrTrafo constructor; no
 // error getter or user callback until an actual selected demand.
 pf,known:=newSourceErrorPF(func(e AbstractVerificationError)(bool,bool){
  if w==nil||w.known==nil||!w.known(e){return false,false}
  matched,ok:=e.(*PreconditionInAppFalse);return ok&&matched!=nil,true
 },func(e AbstractVerificationError)(AbstractVerificationError,bool){
  if w==nil||w.known==nil||w.newError==nil||!w.known(e){return nil,false}
  matched,ok:=e.(*PreconditionInAppFalse);if !ok||matched==nil{return nil,false}
  // Actual selected case fields in declaration order.
  node:=matched.OffendingNode();reason:=matched.Reason();cached:=matched.Cached()
  v,known:=w.newError(node,reason,cached);if !known||v==nil{return nil,false};return v,true
 });if !known{return nil,false}
 errT,known:=sourceNewErrTrafo(pf);if !known{return nil,false}
 x.errT=errT
 x.sourceDefault=&sourceDefaultPluginOwner{self:x,reporter:reporter,logger:logger,fp:fp,predicateErrT:errT}
 _,known=sourceDefaultPluginFields(x);return x,known
}
