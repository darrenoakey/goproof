// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala1272–1275 original UnExp lazy val args=List(exp).
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceUnaryArgumentAdmitted(x UnExp)bool{
 switch x.(type){case *Not,*Minus,*PermMinus:return sourceTerminationProductKnown(x);default:return false}
}
func(b *unExpBase)sourceUnaryArguments()(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 x,k:=b.Self().(UnExp);if !k||!sourceUnaryArgumentAdmitted(x){return no,false}
 v,k:=b.argsOriginal.GetQualified(func()(any,bool){
    e:=x.Exp();if !sourcePureFunctionNodeOwned(e){return nil,false}
    a:=sourcewriterlist.Literal(e);b.sourceUnaryArgs=a;return a,true
 },func(v any)bool{
    a,k:=v.(sourcewriterlist.List[Exp]);if !k||!a.Known()||a.Len()!=1{return false}
    same,k:=sourcewriterlist.Same(a,b.sourceUnaryArgs);return k&&same&&sourcewriterlist.Head(a)==x.Exp()
 });if !k{return no,false};return v.(sourcewriterlist.List[Exp]),true
}
func sourceTerminationUnaryArgs(x UnExp)(sourcewriterlist.List[Exp],bool){
 if !sourceUnaryArgumentAdmitted(x){return sourcewriterlist.List[Exp]{},false}
 owner,k:=x.(interface{sourceUnaryArguments()(sourcewriterlist.List[Exp],bool)})
 if !k{return sourcewriterlist.List[Exp]{},false};return owner.sourceUnaryArguments()
}
