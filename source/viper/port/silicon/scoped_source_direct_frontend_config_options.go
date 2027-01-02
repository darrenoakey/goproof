// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb:
// first seven actual opt definitions after converter initializers.
// common/src/main/scala/config/package.scala 047e66e1.
// Dormant constructor prefix; owner, inherited root binding, remaining
// options and physical CLI effects are not authorized or qualified here.
package silicon

import (
    "unicode/utf8"

    "gobra-direct/viper/deps/scallop"
    "gobra-direct/viper/deps/sourceoption"
)

type sourceDirectSiliconConfigOptionPrefix struct {
    root *scallop.SourceScallopRoot
    converters *sourceDirectSiliconConfigConverterPrefix
    disableSubsumption *scallop.SourceScallopOption[bool]
    includeMethods *scallop.SourceScallopOption[string]
    excludeMethods *scallop.SourceScallopOption[string]
    reportReasonUnknown *scallop.SourceScallopOption[bool]
    recursivePredicateUnfoldings *scallop.SourceScallopOption[int32]
    disableShortCircuitingEvaluations *scallop.SourceScallopOption[bool]
    enableSimplifiedUnfolds *scallop.SourceScallopOption[bool]
}

// Literal original bool opt, with default Some(false), no short, no
// explicit validator/group or required flag, unhidden default description.
func sourceDirectSiliconConfigFalseFlag(root *scallop.SourceScallopRoot,name,description string) (*scallop.SourceScallopOption[bool],bool) {
    conv,known:=root.BoolConverter()
    if !known { return nil,false }
    return scallop.SourceScallopExplicitOption(root,name,0,description,
        func()(sourceoption.Option[bool],bool){return sourceoption.Some(false),true},
        func(bool)(bool,bool){return true,true},
        false,"arg",false,true,conv)
}

// Original explicit singleArgConverter(s => config.wildcardToRegex(s)).
// Existing direct package member is the four literal Java String.replace
// calls in original order, qualified only for valid represented UTF-8.
func sourceDirectSiliconConfigWildcardOption(root *scallop.SourceScallopRoot,name,description,defaultValue string) (*scallop.SourceScallopOption[string],bool) {
    conv,known:=scallop.SourceScallopSingleConverter(func(s string)(string,bool){
        if !utf8.ValidString(s) || ConfigPkg==nil { return "",false }
        return ConfigPkg.WildcardToRegex(s),true
    })
    if !known { return nil,false }
    return scallop.SourceScallopExplicitOption(root,name,0,description,
        func()(sourceoption.Option[string],bool){return sourceoption.Some(defaultValue),true},
        func(string)(bool,bool){return true,true},
        false,"arg",false,true,conv)
}

// The actual inherited root must be supplied by the original superclass
// owner; this partial constructor does not create a replacement root.
func newSourceDirectSiliconConfigOptionPrefix(root *scallop.SourceScallopRoot,converters *sourceDirectSiliconConfigConverterPrefix) (*sourceDirectSiliconConfigOptionPrefix,bool) {
    if root==nil || !root.Known() || converters==nil ||
        converters.smtlibOptions==nil || converters.assertionMode==nil ||
        converters.exhaleMode==nil || converters.saturationTimeoutWeights==nil {
        return nil,false
    }
    v:=&sourceDirectSiliconConfigOptionPrefix{root:root,converters:converters}
    var known bool
    v.disableSubsumption,known=sourceDirectSiliconConfigFalseFlag(root,"disableSubsumption",
        "Don't add assumptions gained by verifying an assert statement")
    if !known { return nil,false }
    v.includeMethods,known=sourceDirectSiliconConfigWildcardOption(root,"includeMethods",
        "Include methods in verification (default: '*'). Wildcard characters are '?' and '*'. ",".*")
    if !known { return nil,false }
    // Original excludeMethods has the implicit String converter, unlike
    // includeMethods' explicit wildcard converter.
    excludeConverter,known:=root.StringConverter()
    if !known { return nil,false }
    v.excludeMethods,known=scallop.SourceScallopExplicitOption(root,"excludeMethods",
        0,"Exclude methods from verification (default: ''). Is applied after the include pattern.",
        func()(sourceoption.Option[string],bool){return sourceoption.Some(""),true},
        func(string)(bool,bool){return true,true},
        false,"arg",false,true,excludeConverter)
    if !known { return nil,false }
    v.reportReasonUnknown,known=sourceDirectSiliconConfigFalseFlag(root,"reportReasonUnknown",
        "For every verification error, include the reason the SMT solver reported unknown.")
    if !known { return nil,false }
    unfoldingConverter,known:=root.IntConverter()
    if !known { return nil,false }
    v.recursivePredicateUnfoldings,known=scallop.SourceScallopExplicitOption(root,"recursivePredicateUnfoldings",0,
        "Evaluate n unfolding expressions in the body of predicates that (transitively) unfold "+
        "other instances of themselves (default: 1)",
        func()(sourceoption.Option[int32],bool){return sourceoption.Some(int32(1)),true},
        func(int32)(bool,bool){return true,true},
        false,"arg",false,true,unfoldingConverter)
    if !known { return nil,false }
    v.disableShortCircuitingEvaluations,known=sourceDirectSiliconConfigFalseFlag(root,"disableShortCircuitingEvaluations",
        "Disable short-circuiting evaluation of AND, OR. If disabled, "+
        "evaluating e.g., i > 0 && f(i), will fail if f's precondition requires i > 0.")
    if !known { return nil,false }
    v.enableSimplifiedUnfolds,known=sourceDirectSiliconConfigFalseFlag(root,"enableSimplifiedUnfolds",
        "Enable an optimization that reuses the results of verifying a predicate to simplify the process "+
        "of unfolding it (via an unfold statement or an unfolding expression).")
    if !known { return nil,false }
    // logLevel's original toUpperCase uses the actual default locale.
    // That converter and all later options remain unbound.
    return v,true
}
