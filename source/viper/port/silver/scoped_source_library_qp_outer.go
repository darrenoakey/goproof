// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// QuantifiedPermissions.scala165–179 source List outer views; parser
// Translator.scala597–599 actual tail then head left fold.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceLibraryQPDesugarOuter(q *Forall)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 original,known:=sourceLibraryQuantifierFields(q)
 if !known||!original.vars.list.Known()||!original.triggers.list.Known(){return no,false}
 inhaling,known:=sourcePermissionView(q,true);if !known{return no,false}
 in,ok:=inhaling.(*Forall);if !ok{return no,false}
 same,known:=sourcePermissionNodeProductEqual(in,q);if !known{return no,false}
 if same{
    selected,known:=sourceLibraryQPDoDesugar(q,make(map[Exp]bool));if !known{return no,false}
    return sourcewriterlist.CovariantView[*Forall,Exp](selected)
 }
 exhaling,known:=sourcePermissionView(q,false);if !known{return no,false}
 ex,ok:=exhaling.(*Forall);if !ok{return no,false}
 a,known:=sourceLibraryQPDoDesugar(in,make(map[Exp]bool));if !known{return no,false}
 b,known:=sourceLibraryQPDoDesugar(ex,make(map[Exp]bool));if !known{return no,false}
 // Original full desugaredIn and desugaredEx before independent maps.
 mappedIn:=sourcewriterlist.Map(a,func(f *Forall)Exp{
    return NewInhaleExhaleExp(f,NewTrueLit(q.Pos(),q.Info(),NoTrafos),q.Pos(),q.Info(),NoTrafos)
 })
 mappedEx:=sourcewriterlist.Map(b,func(f *Forall)Exp{
    return NewInhaleExhaleExp(NewTrueLit(q.Pos(),q.Info(),NoTrafos),f,q.Pos(),q.Info(),NoTrafos)
 })
 return sourcewriterlist.Concat(mappedIn,mappedEx),true
}
func sourceLibraryQPTranslatorResult(q *Forall)(Exp,bool){
 result,known:=sourceLibraryQPDesugarOuter(q);if !known||result.IsEmpty(){return nil,false}
 // Original desugaredForalls.tail.foldLeft(desugaredForalls.head).
 tail:=sourcewriterlist.DropOne(result)
 current:=sourcewriterlist.Head(result)
 tail.Each(func(f Exp){current=NewAnd(current,f,q.Pos(),q.Info(),q.ErrT())})
 return current,true
}
