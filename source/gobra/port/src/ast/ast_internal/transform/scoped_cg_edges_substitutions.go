// Pinned Gobra CGEdgesTerminationTransform.scala:99–103.
// Actual source implMethArgs.zip(m.args).toMap.updated(...) producer,
// with receiver construction separated at its original evaluation point.
// Dormant pending the exact internal TypeAssertion and Kiama source.
package transform

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
)

// Finish the actual ordered zip Vector of pairs prior to toMap. Source
// zip stops at the shorter argument vector. Tuple wrapper identity is
// not observed by MapBuilder; the actual Parameter.In key and value
// occurrences are retained without reconstruction.
func scopedCGEdgesParameterArgumentSubstitutions(implArgs,args []*in.ParameterIn)(in.SourceParameterInSubstitutions,bool){
    var zero in.SourceParameterInSubstitutions
    pairs:=make([]scalachamp.MapEntry[*in.ParameterIn,in.Expr],min(len(implArgs),len(args)))
    for i:=range pairs{
        if implArgs[i]==nil||args[i]==nil{return zero,false}
        pairs[i]=scalachamp.MapEntry[*in.ParameterIn,in.Expr]{Key:implArgs[i],Value:args[i]}
    }
    ops,ok:=in.NewSourceParameterInSubstitutionOps()
    if !ok{return zero,false}
    builder,ok:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !ok||!builder.AddEntries(pairs){return zero,false}
    return builder.Result(),true
}

// Original .updated(implMethRecv, in.TypeAssertion(m.receiver,subT)(src)).
// Source evaluates the actual TypeAssertion only AFTER zip.toMap has
// succeeded. Keep this separate from the earlier builder because the
// original TypeAssertion's eager typ derived val and occurrence/copy
// semantics remain an independent internal AST prerequisite.
func scopedCGEdgesParameterReceiverSubstitution(substs in.SourceParameterInSubstitutions,
    receiver *in.ParameterIn,assertion *in.TypeAssertion,
) (in.SourceParameterInSubstitutions,bool){
    if !substs.Valid()||receiver==nil||assertion==nil{return in.SourceParameterInSubstitutions{},false}
    return substs.Updated(receiver,assertion)
}

// Actual marked implMethArgs.zip(m.args) retains the whole fresh
// shorter tuple Vector before the selected original Map builder.
func scopedCGEdgesParameterArgumentSource(implArgs,args in.SourceDesugarResultVector[*in.ParameterIn])(in.SourceParameterInSubstitutions,bool){
    type pair struct{impl,arg *in.ParameterIn}
    var zero in.SourceParameterInSubstitutions
    zipped:=make([]*pair,min(implArgs.Len(),args.Len()))
    for i:=range zipped{
        left,right:=implArgs.At(i),args.At(i)
        if left==nil||right==nil{return zero,false}
        zipped[i]=&pair{impl:left,arg:right}
    }
    actual:=in.NewSourceDesugarResultVectorFromMappedResult(zipped)
    ops,known:=in.NewSourceParameterInSubstitutionOps();if !known{return zero,false}
    builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !known{return zero,false}
    for i:=0;i<actual.Len();i++{
        p:=actual.At(i)
        if !builder.Add(p.impl,p.arg){return zero,false}
    }
    return builder.Result(),true
}
