// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// DefaultPredicateEncoding.scala92–109 actual marked argument map,
// ViperWriter.scala228–231 source Writer.sequence result.
package defaults
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/translator/context"
    "gobra-direct/translator/util"
    vpr "gobra-direct/viper/silver"
)
type sourcePredicateEncodingUnavailable struct{}
func(sourcePredicateEncodingUnavailable)Error()string{return "actual predicate encoding source argument Vector unavailable"}
type sourcePredicateLowerBinding struct{
    args in.SourceDesugarResultVector[vpr.Exp]
    loc *vpr.PredicateAccess
}
func sourcePredicateExpressions(args in.SourceDesugarResultVector[in.Expr],ctx context.Context)util.CodeWriter[in.SourceDesugarResultVector[vpr.Exp]]{
    writers:=make([]util.CodeWriter[vpr.Exp],args.Len())
    for i:=range writers{writers[i]=ctx.Expression(args.At(i))}
    return util.ScopedSourceSequenceWriters(in.NewSourceDesugarResultVectorFromMappedResult(writers))
}
