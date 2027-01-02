// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ImpureAssumeRewriter.scala82–107 original split and rewriteInhale
// selected actual List result, fresh constructor per expression.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceImpureAssumeSplit(e Exp,active map[Exp]bool)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp]
 if !sourcePureFunctionNodeOwned(e)||active[e]{return no,false}
 active[e]=true;defer delete(active,e)
 if and,ok:=e.(*And);ok{
    // Original non-extractor and.left callback completes before
    // independently demanding and.right.
    left,known:=sourceImpureAssumeSplit(and.Left(),active);if !known{return no,false}
    right,known:=sourceImpureAssumeSplit(and.Right(),active);if !known{return no,false}
    return sourcewriterlist.Concat(left,right),true
 }
 return sourcewriterlist.Literal(e),true
}
func sourceImpureAssumeRewriteInhale(inhale *Inhale)(*Seqn,bool){
 if inhale==nil||inhale.Self()!=inhale{return nil,false}
 exp:=inhale.Exp()
 var exps sourcewriterlist.List[Exp];var known bool
 if and,ok:=exp.(*And);ok{exps,known=sourceImpureAssumeSplit(and,make(map[Exp]bool));if !known{return nil,false}}else{
    if !sourcePureFunctionNodeOwned(exp){return nil,false};exps=sourcewriterlist.Literal(exp)
 }
 // Original complete strict map then independent empty declarations,
 // and only then original inhale metadata.
 mapped:=sourcewriterlist.Map(exps,func(e Exp)*Inhale{return NewInhale(e,e.Pos(),e.Info(),e.ErrT())})
 statements,known:=sourcewriterlist.CovariantView[*Inhale,Stmt](mapped);if !known{return nil,false}
 declarations:=sourcewriterlist.Nil[Declaration]()
 return newSourceParsedSeqn(sourceParsedSeqnFields{statements:statements,declarations:declarations},inhale.Pos(),inhale.Info(),inhale.ErrT())
}
