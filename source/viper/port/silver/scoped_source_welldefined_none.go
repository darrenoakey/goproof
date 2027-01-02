// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expressions.scala266–280 original isKnownWellDefined(...,None),
// selected actual source List subExps and marked FAP Option.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceKnownWellDefinedNone(e Exp,active map[Exp]bool)(bool,bool){
 if !sourceParsedProductAdmitted(e)||active[e]{return false,false}
 active[e]=true;defer delete(active,e)
 switch x:=e.(type){
 case *FieldAccessPredicate:
    loc,ok:=x.Loc().(*FieldAccess);if !ok||loc==nil||loc.Self()!=loc{return false,false}
    perm,known:=ScopedSourceAccessPermissionOption(x);if !known{return false,false}
    receiver:=loc.Rcv()
    yes,known:=sourceKnownWellDefinedNone(receiver,active);if !known||!yes{return yes,known}
    if perm.IsEmpty(){return true,true}
    return sourceKnownWellDefinedNone(perm.Get(),active)
 case *FieldAccess,*Unfolding,*Applying,*Asserting,*SeqIndex,*MapLookup,*Div,*Mod:
    return false,true
 case *FuncApp:
    // Original explicit program None conservative, no argument query.
    return false,true
 default:
    children,known:=sourceParsedExpSubExps(e);if !known{return false,false}
    valid:=true
    all:=sourcewriterlist.Forall(children,func(child Exp)bool{
        yes,known:=sourceKnownWellDefinedNone(child,active);if !known{valid=false;return false};return yes
    })
    return all,valid
 }
}
