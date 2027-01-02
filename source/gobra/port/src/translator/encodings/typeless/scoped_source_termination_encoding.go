// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationEncoding.scala75–92 selected concrete retained
// internal measure fields and code Writer collection results.
package typeless
import(
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/context"
    "gobra-direct/translator/util"
    gobrautil "gobra-direct/util"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)
func sourceTerminationCondition(cond ast.SourceAstOption[in.Expr],ctx context.Context)util.CodeWriter[sourceoption.Option[vpr.Exp]]{
    var mapped sourceoption.Option[util.CodeWriter[vpr.Exp]]
    if cond.IsEmpty(){mapped=sourceoption.None[util.CodeWriter[vpr.Exp]]()}else{mapped=sourceoption.Some(ctx.Expression(cond.Get()))}
    if mapped.IsEmpty(){return util.UnitWriter[util.CodeKind](sourceoption.None[vpr.Exp]())}
    return util.Map(mapped.Get(),func(exp vpr.Exp)sourceoption.Option[vpr.Exp]{return sourceoption.Some(exp)})
}
func(e *TerminationEncoding)sourceTerminationAssertion(measure in.TerminationMeasure,ctx context.Context,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)util.CodeWriter[vpr.Exp]{
    tuple,cond,known:=in.ScopedSourceTerminationMeasureFields(measure)
    if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual termination measure source fields"})}
    switch measure.(type){
    case in.TupleTerminationMeasure:
        return util.FlatMap(sourceTerminationCondition(cond,ctx),func(c sourceoption.Option[vpr.Exp])util.CodeWriter[vpr.Exp]{
            writers:=make([]util.CodeWriter[vpr.Exp],tuple.Len())
            for i:=range writers{
                switch x:=tuple.At(i).(type){
                case in.Expr:writers[i]=ctx.Expression(x)
                case *in.Access:writers[i]=e.predicateInstance(x,ctx)
                default:gobrautil.Violation("invalid tuple measure argument")
                }
            }
            type binding struct{values in.SourceDesugarResultVector[vpr.Exp];last vpr.Exp}
            seq:=util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(writers))
            bound:=util.Map(seq,func(v in.SourceDesugarResultVector[vpr.Exp])*binding{
                var last vpr.Exp
                switch measure.(type){
                case in.ItfMethodMeasure:last=e.itfMethodApp(pos,info,errT)
                case in.NonItfMethodMeasure:last=e.nonItfMethodApp(pos,info,errT)
                default:panic(rt.NewMatchError(measure))
                }
                return &binding{v,last}
            })
            return util.Map(bound,func(b *binding)vpr.Exp{
                values,known:=sourcewritervec.AppendOne(b.values.SourceEffects(),b.last)
                if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source decreases tuple append"})}
                result,known:=vpr.NewScopedSourceDecreasesTuple(vpr.SourceDomainSeqVector(values),c,pos,info,errT)
                if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source DecreasesTuple"})};return result
            })
        })
    case in.WildcardMeasure:
        return util.Map(sourceTerminationCondition(cond,ctx),func(c sourceoption.Option[vpr.Exp])vpr.Exp{
            result,known:=vpr.NewScopedSourceDecreasesWildcard(c,pos,info,errT)
            if !known{panic(in.ScopedLookupTableUnavailable{Stage:"actual source DecreasesWildcard"})};return result
        })
    default:panic(rt.NewMatchError(measure))
    }
}
