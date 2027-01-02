// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/Config.scala

package silicon

import (
	"fmt"
	"io"
	"math"
	"os"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Config is class Config(args: Seq[String]) extends SilFrontendConfig(args, "Silicon").
//
// Attention: Don't use options to compute default values! This will cause
// a crash when help is printed (--help) because of the order in which things
// are initialised.
//
// The command line is parsed by configParser (below), which knows the options of the parent class as
// well. The parent's options are then handed to silver.NewSilFrontendConfigBase, which stores them.
type Config struct {
 sourceDirect *sourceDirectSiliconConfigOwner
 sourceFlyweight *sourceConfigFlyweightWitness
 sourceSaturation *sourceConfigSaturationWitness
 sourceDependency *sourceConfigDependencyWitness
	*silver.SilFrontendConfigBase
	parser *configParser
	// verified is ScallopConfBase.verified.
	verified bool
	// exit_ and printHelp_ are the parent's private vars _exit and _printHelp, see OnError.
	exit_      bool
	printHelp_ bool
	// validations are the functions registered with validateOpt, validate and validateFileOpt.
	validations []func() rt.Either[string, struct{}]

	/* Command-line options */

	disableSubsumption                   silver.ScallopOption[bool]
	includeMethods                       silver.ScallopOption[string]
	excludeMethods                       silver.ScallopOption[string]
	reportReasonUnknown                  silver.ScallopOption[bool]
	recursivePredicateUnfoldings         silver.ScallopOption[int]
	disableShortCircuitingEvaluations    silver.ScallopOption[bool]
	enableSimplifiedUnfolds              silver.ScallopOption[bool]
	logLevel                             silver.ScallopOption[string]
	logger                               rt.Map[string, string]
	timeout                              silver.ScallopOption[int]
	assertTimeout                        silver.ScallopOption[int]
	checkTimeout                         silver.ScallopOption[int]
	disableNL                            silver.ScallopOption[bool]
	proverSaturationTimeout              silver.ScallopOption[int]
	pushTimeout                          silver.ScallopOption[int]
	rawProverSaturationTimeoutWeights    silver.ScallopOption[*ProverSaturationTimeoutWeights]
	proverEnableTimeBounds               silver.ScallopOption[bool]
	z3ResourcesPerMillisecond            silver.ScallopOption[int]
	cvc5ResourcesPerMillisecond          silver.ScallopOption[int]
	proverRandomizeSeeds                 silver.ScallopOption[bool]
	tempDirectory                        silver.ScallopOption[string]
	enableTempDirectory                  silver.ScallopOption[bool]
	rawZ3Exe                             silver.ScallopOption[string]
	rawCvc5Exe                           silver.ScallopOption[string]
	rawProverLogFile                     silver.ScallopOption[ConfigValue[string]]
	rawProverArgs                        silver.ScallopOption[string]
	proverConfigArgs                     silver.ScallopOption[rt.Map[string, string]]
	assertionMode                        silver.ScallopOption[AssertionMode]
	splitTimeout                         silver.ScallopOption[int]
	disableValueMapCaching               silver.ScallopOption[bool]
	disableISCTriggers                   silver.ScallopOption[bool]
	disableChunkOrderHeuristics          silver.ScallopOption[bool]
	enablePredicateTriggersOnInhale      silver.ScallopOption[bool]
	disableCaches                        silver.ScallopOption[bool]
	disableFunctionUnfoldTrigger         silver.ScallopOption[bool]
	moreCompleteExhale                   silver.ScallopOption[bool]
	maskHeapMode                         silver.ScallopOption[bool]
	simplifyOnConsume                    silver.ScallopOption[bool]
	moreJoins                            silver.ScallopOption[*rt.EnumValue]
	exhaleModeOption                     silver.ScallopOption[ExhaleMode]
	exhaleModeOptionQP                   silver.ScallopOption[ExhaleMode]
	unsafeWildcardOptimization           silver.ScallopOption[bool]
	numberOfErrorsToReport               silver.ScallopOption[int]
	stateConsolidationMode               silver.ScallopOption[*rt.EnumValue]
	numberOfParallelVerifiers            silver.ScallopOption[int]
	parallelizeBranches                  silver.ScallopOption[bool]
	generateBlockMessages                silver.ScallopOption[bool]
	printTranslatedProgram               silver.ScallopOption[bool]
	printMethodCFGs                      silver.ScallopOption[bool]
	logConfig                            silver.ScallopOption[string]
	reportStateAfter                     silver.ScallopOption[int]
	disableCatchingExceptions            silver.ScallopOption[bool]
	enableBranchconditionReporting       silver.ScallopOption[bool]
	setAxiomatizationFile                silver.ScallopOption[string]
	multisetAxiomatizationFile           silver.ScallopOption[string]
	sequenceAxiomatizationFile           silver.ScallopOption[string]
	mapAxiomatizationFile                silver.ScallopOption[string]
	useOldAxiomatization                 silver.ScallopOption[bool]
	disableHavocHack407                  silver.ScallopOption[bool]
	conditionalizePermissions            silver.ScallopOption[bool]
	alternativeFunctionVerificationOrder silver.ScallopOption[bool]
	prover                               silver.ScallopOption[string]
	enableDebugging                      silver.ScallopOption[bool]
	enableUnsatCores                     silver.ScallopOption[bool]
	dependencyAnalysis                   silver.ScallopOption[string]
	enableDependencyAnalysisDebugging    silver.ScallopOption[bool]
	disableInfeasiblePaths               silver.ScallopOption[bool]

	/* Lazy vals and nested objects */

	defaultProverSaturationTimeoutWeights *ProverSaturationTimeoutWeights
	rawCombinedSaturationTimeoutWeights_  rt.Lazy[*ProverSaturationTimeoutWeights]
	proverSaturationTimeouts              rt.Lazy[*ProverSaturationTimeoutsT]
	outputProverLog                       rt.Lazy[bool]
	z3Exe                                 rt.Lazy[string]
	cvc5Exe                               rt.Lazy[string]
	proverArgs                            rt.Lazy[rt.Option[string]]
	proverTimeout                         rt.Lazy[int]
	useFlyweight                          rt.Lazy[bool]
	exhaleMode                            rt.Lazy[ExhaleMode]
	exhaleModeQP                          rt.Lazy[ExhaleMode]
	isDependencyAnalysisEnabled           rt.Lazy[bool]
	dependencyAnalysisOptions             rt.Lazy[*DependencyAnalysisOptions]
	analyzeInfeasiblePaths                rt.Lazy[bool]
}

// NewConfig is the constructor of Config, including the final verify().
func NewConfig(args []string) *Config {
	c := &Config{
		parser:                                newConfigParser(args),
		defaultProverSaturationTimeoutWeights: NewProverSaturationTimeoutWeights(1, 0.5, 0.4, 0, 0),
	}
	c.parser.defineParentOptions()
	c.defineOptions()
	c.defineValidations()

	/* Finalise configuration */

	c.verify()
	return c
}

// verify is ScallopConf.verify(): it parses the arguments, computes all option values and runs the validations.
func (c *Config) verify() { c.requireOrdinaryConfigProjection();
	rt.TryCatch(func() struct{} {
		c.verified = true
		helpRequested := c.parser.isHelpRequested()
		parseError := c.parser.parseAll()
		c.SilFrontendConfigBase = silver.NewSilFrontendConfigBase(c.parser.parentArgs(), "Silicon")
		c.InitSelf(c)
		if parseError != nil {
			// Scallop parses again, and fails again, whenever an option is accessed later on.
			c.FailOptions(parseError)
			c.parser.failOptions(parseError)
		}
		// Help takes precedence over all errors in the arguments.
		if helpRequested {
			panic(newConfigHelp())
		}
		if parseError != nil {
			panic(parseError)
		}
		c.parser.verify()
		for _, v := range c.validations {
			if r := v(); r.IsLeft() {
				panic(newConfigScallopException("ValidationFailure", r.LeftGet()))
			}
		}
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		c.OnError(e)
		return struct{}{}, true
	}, nil)
}

// AssertVerified is ScallopConf.assertVerified(): it checks that this Conf object is verified.
// If it is not, it throws an exception.
func (c *Config) AssertVerified() {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        root,known:=owner.base.ScopedSiliconSourceRoot()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.assertVerified owner unavailable"}) }
        verified,known:=root.SourceScallopRootVerified()
        if !known || !verified { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.assertVerified exception held"}) }
        return
    }
	if !c.verified {
		panic(newConfigScallopException("IncompleteBuildException", "It seems you tried to get option value before you constructed all options (maybe you forgot to call .verify method?). Please, move all extraction of values to after 'verify' method in ScallopConf."))
	}
}

// Exit is SilFrontendConfig.exit: _printHelp || parseOnly.toOption.getOrElse(_exit).
func (c *Config) Exit() bool {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        value,known:=owner.sourceExit()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.Exit unavailable"}) }
        return value
    }
	return c.printHelp_ || c.ParseOnly().ToOption().GetOrElse(func() bool { return c.exit_ })
}

// OnError is SilFrontendConfig.onError, with the match on the scallop exceptions that the parent's Go
// counterpart leaves open. `case Version` cannot occur, since neither class defines a version string.
func (c *Config) OnError(e error) { c.requireOrdinaryConfigProjection();
	c.exit_ = true

	switch x := e.(type) {
	case *configHelp:
		c.printHelp_ = true
		c.parser.printHelp(c.Banner(), 120)
	case *configScallopException:
		c.SetError(rt.Some(x.GetMessage()))
	default:
		panic(e)
	}
}

/* Argument converter */

// smtlibOptionsConverter: private val smtlibOptionsConverter: ValueConverter[Map[String, String]]
func (*Config) smtlibOptionsConverter() configValueConverter[rt.Map[string, string]] {
	return configValueConverter[rt.Map[string, string]]{
		argType: configArgList,
		parse: func(s []configCall) rt.Either[string, rt.Option[rt.Map[string, string]]] {
			switch {
			case len(s) == 1 && len(s[0].F2) == 1:
				var config rt.Map[string, string]
				/* Separate individual key=value pairs */
				for _, part := range configJavaSplit(s[0].F2[0], " ") {
					part = configJavaTrim(part)
					if part == "" {
						continue
					}
					/* Split key=value pairs */
					kv := configJavaSplit(part, "=")
					if len(kv) != 2 {
						return rt.Left[string, rt.Option[rt.Map[string, string]]](
							fmt.Sprintf("unexpected arguments '%s'", strings.Join(kv, ", ")))
					}
					config = config.Updated(kv[0], kv[1])
				}
				return rt.Right[string, rt.Option[rt.Map[string, string]]](rt.Some(config))
			case len(s) == 0:
				return rt.Right[string, rt.Option[rt.Map[string, string]]](rt.None[rt.Map[string, string]]())
			default:
				return rt.Left[string, rt.Option[rt.Map[string, string]]]("unexpected arguments")
			}
		},
	}
}

// assertionModeConverter: private val assertionModeConverter: ValueConverter[AssertionMode]
func (*Config) assertionModeConverter() configValueConverter[AssertionMode] {
	return configValueConverter[AssertionMode]{
		argType: configArgList,
		parse: func(s []configCall) rt.Either[string, rt.Option[AssertionMode]] {
			switch {
			// (?i)(pp)
			case len(s) == 1 && len(s[0].F2) == 1 && strings.ToLower(s[0].F2[0]) == "pp":
				return rt.Right[string, rt.Option[AssertionMode]](rt.Some[AssertionMode](PushPop))
			// (?i)(sc)
			case len(s) == 1 && len(s[0].F2) == 1 && strings.ToLower(s[0].F2[0]) == "sc":
				return rt.Right[string, rt.Option[AssertionMode]](rt.Some[AssertionMode](SoftConstraints))
			case len(s) == 0:
				return rt.Right[string, rt.Option[AssertionMode]](rt.None[AssertionMode]())
			default:
				return rt.Left[string, rt.Option[AssertionMode]]("unexpected arguments")
			}
		},
	}
}

// exhaleModeConverter: private val exhaleModeConverter: ValueConverter[ExhaleMode]
func (*Config) exhaleModeConverter() configValueConverter[ExhaleMode] {
	return configValueConverter[ExhaleMode]{
		argType: configArgList,
		parse: func(s []configCall) rt.Either[string, rt.Option[ExhaleMode]] {
			if len(s) == 1 && len(s[0].F2) == 1 {
				switch s[0].F2[0] {
				case "0":
					return rt.Right[string, rt.Option[ExhaleMode]](rt.Some[ExhaleMode](Greedy))
				case "1":
					return rt.Right[string, rt.Option[ExhaleMode]](rt.Some[ExhaleMode](MoreComplete))
				case "2":
					return rt.Right[string, rt.Option[ExhaleMode]](rt.Some[ExhaleMode](MoreCompleteOnDemand))
				}
			}
			if len(s) == 0 {
				return rt.Right[string, rt.Option[ExhaleMode]](rt.None[ExhaleMode]())
			}
			return rt.Left[string, rt.Option[ExhaleMode]]("unexpected arguments")
		},
	}
}

// saturationTimeoutWeightsConverter:
// private val saturationTimeoutWeightsConverter: ValueConverter[ProverSaturationTimeoutWeights]
func (*Config) saturationTimeoutWeightsConverter() configValueConverter[*ProverSaturationTimeoutWeights] {
	return configValueConverter[*ProverSaturationTimeoutWeights]{
		argType: configArgList,
		parse: func(s []configCall) rt.Either[string, rt.Option[*ProverSaturationTimeoutWeights]] {
			switch {
			case len(s) == 1 && len(s[0].F2) == 1:
				trimmedString := configJavaTrim(s[0].F2[0])
				if !strings.HasPrefix(trimmedString, "[") || !strings.HasSuffix(trimmedString, "]") {
					return rt.Left[string, rt.Option[*ProverSaturationTimeoutWeights]]("weights must be provided inside square brackets")
				}
				/* Drop leading/trailing '[' and ']'. The checks above guarantee at least two characters. */
				weightsString := trimmedString[1 : len(trimmedString)-1]

				/* Split at commas, try to convert to floats, keep only positive ones */
				var weights []float32
				for _, w := range configJavaSplit(weightsString, ",") {
					if f, ok := configParseFloat(w); ok && 0 <= f {
						weights = append(weights, f)
					}
				}

				if len(weights) == ProverSaturationTimeoutWeightsObj.NumberOfWeights() {
					result := ProverSaturationTimeoutWeightsObj.From(weights)
					rt.Require(result.IsDefined(), func() string { return "Unexpected mismatch" })
					/* Should always succeed due to above length check */
					return rt.Right[string, rt.Option[*ProverSaturationTimeoutWeights]](result)
				}
				return rt.Left[string, rt.Option[*ProverSaturationTimeoutWeights]](
					fmt.Sprintf("expected %d non-negative floats", ProverSaturationTimeoutWeightsObj.NumberOfWeights()))
			case len(s) == 0:
				return rt.Right[string, rt.Option[*ProverSaturationTimeoutWeights]](rt.None[*ProverSaturationTimeoutWeights]())
			default:
				return rt.Left[string, rt.Option[*ProverSaturationTimeoutWeights]]("unexpected arguments")
			}
		},
	}
}

/* Command-line options */

// defineOptions performs the opt[..](..) and props[..](..) calls of the class body, in source order.
// The two lazy options (simplifyOnConsume, maskHeapMode) come last, in this order: Scala
// defines them when the validations first refer to them.
func (c *Config) defineOptions() { c.requireOrdinaryConfigProjection();
	p := c.parser

	configOpt(p, &c.disableSubsumption, "disableSubsumption",
		"Don't add assumptions gained by verifying an assert statement",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.includeMethods, "includeMethods",
		"Include methods in verification (default: '*'). Wildcard characters are '?' and '*'. ",
		rt.Some[string](".*"),
		configSingleArgConverter(ConfigPkg.WildcardToRegex, nil))
	configOpt(p, &c.excludeMethods, "excludeMethods",
		"Exclude methods from verification (default: ''). Is applied after the include pattern.",
		rt.Some[string](""),
		configStringConverter())
	configOpt(p, &c.reportReasonUnknown, "reportReasonUnknown",
		"For every verification error, include the reason the SMT solver reported unknown.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.recursivePredicateUnfoldings, "recursivePredicateUnfoldings",
		"Evaluate n unfolding expressions in the body of predicates that (transitively) unfold " +
			"other instances of themselves (default: 1)",
		rt.Some[int](1),
		configIntConverter())
	configOpt(p, &c.disableShortCircuitingEvaluations, "disableShortCircuitingEvaluations",
		"Disable short-circuiting evaluation of AND, OR. If disabled, " +
			"evaluating e.g., i > 0 && f(i), will fail if f's precondition requires i > 0.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.enableSimplifiedUnfolds, "enableSimplifiedUnfolds",
		"Enable an optimization that reuses the results of verifying a predicate to simplify the process " +
			"of unfolding it (via an unfold statement or an unfolding expression).",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.logLevel, "logLevel",
		"One of the log levels ALL, TRACE, DEBUG, INFO, WARN, ERROR, OFF",
		rt.None[string](),
		configSingleArgConverter(strings.ToUpper, nil))
	configProps(p, &c.logger, "L", "Set level of certain internal loggers", "logger", "level")
	configOpt(p, &c.timeout, "timeout",
		"Time out after approx. n seconds. The timeout is for the whole verification, " +
			"not per method or proof obligation (default: 0, i.e. no timeout).",
		rt.Some[int](0),
		configIntConverter())
	configOpt(p, &c.assertTimeout, "assertTimeout",
		"Timeout (in ms) per SMT solver assertion (default: 0, i.e. no timeout). ",
		rt.None[int](),
		configIntConverter())
	configOpt(p, &c.checkTimeout, "checkTimeout",
		"Timeout (in ms) per SMT solver check. Solver checks differ from solver asserts " +
			"in that a failing assert always yields a verification error whereas a failing " +
			"check doesn't, at least not directly. However, failing checks might result in " +
			"performance degradation, e.g. when a dead program path is nevertheless explored, " +
			"and indirectly in verification failures due to incompletenesses, e.g. when " +
			"the held permission amount is too coarsely underapproximated (default: 10). ",
		rt.Some[int](10),
		configIntConverter())
	configOpt(p, &c.disableNL, "disableNL",
		"Disable non-linear integer arithmetic when using Z3",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.proverSaturationTimeout, "proverSaturationTimeout",
		"Timeout (in ms) used for the prover's state saturation calls (default: 100). " +
			"A timeout of 0 disables all saturation checks.",
		rt.Some[int](100),
		configIntConverter())
	configOpt(p, &c.pushTimeout, "pushTimeout",
		"Timeout (in ms) per push operation in the SMT solver. (default: 0, i.e. no timeout). ",
		rt.Some[int](0),
		configIntConverter())
	configOpt(p, &c.rawProverSaturationTimeoutWeights, "proverSaturationTimeoutWeights",
		"Weights used to compute the effective timeout for the prover's state saturation " +
			"calls, which are made at various points during a symbolic execution. The effective" +
			" timeouts for a particular saturation call is computed by multiplying the " +
			"corresponding weight with the base timeout for saturation calls. " +
			"Defaults to the following weights:\n" +
			"    after program preamble: " +
			configFloatToString(c.defaultProverSaturationTimeoutWeights.AfterPreamble()) +
			"\n" +
			"    after inhaling a method's or function's precondition: " +
			configFloatToString(c.defaultProverSaturationTimeoutWeights.AfterContract()) +
			"\n" +
			"    after unfold: " +
			configFloatToString(c.defaultProverSaturationTimeoutWeights.AfterUnfold()) +
			"\n" +
			"    after inhale (including inhaling a callee's postcondition or a loop invariant): " +
			configFloatToString(c.defaultProverSaturationTimeoutWeights.AfterInhale()) +
			"\n" +
			"    before repeated prover queries: " +
			configFloatToString(c.defaultProverSaturationTimeoutWeights.BeforeRepetition()) +
			"\n" +
			"Weights must be non-negative, a weight of 0 disables the corresponding saturation " +
			"call and a minimal timeout of 10ms is enforced.",
		rt.Some[*ProverSaturationTimeoutWeights](c.defaultProverSaturationTimeoutWeights),
		c.saturationTimeoutWeightsConverter())
	configOpt(p, &c.proverEnableTimeBounds, "proverEnableTimeBounds",
		"Use timeouts instead of prover's resource bounds",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.z3ResourcesPerMillisecond, "z3ResourcesPerMillisecond",
		"Z3 resources per milliseconds. Is used to convert timeouts to resource bounds.",
		rt.Some[int](10000),
		configIntConverter())
	configOpt(p, &c.cvc5ResourcesPerMillisecond, "cvc5ResourcesPerMillisecond",
		"CVC5 resources per milliseconds. Is used to convert timeouts to resource bounds.",
		rt.Some[int](50),
		configIntConverter())
	configOpt(p, &c.proverRandomizeSeeds, "proverRandomizeSeeds",
		"Set various random seeds of the prover to random values",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.tempDirectory, "tempDirectory",
		"Path to which all temporary data will be written (default: ./tmp)",
		rt.Some[string]("./tmp"),
		configStringConverter())
	configOpt(p, &c.enableTempDirectory, "enableTempDirectory",
		"Enable the creation of temporary directory to log prover interactions (default: ./tmp)",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.rawZ3Exe, "z3Exe",
		"Z3 executable. The environment variable " +
			Z3ProverStdIOObj.ExeEnvironmentalVariable() +
			" can also be used to specify the path of the executable.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.rawCvc5Exe, "cvc5Exe",
		"cvc5 executable. The environment variable " +
			Cvc5ProverStdIOObj.ExeEnvironmentalVariable() +
			" can also be used to specify the path of the executable.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.rawProverLogFile, "proverLogFile",
		"Log file containing the interaction with the prover, " +
			"extension " +
			c.ProverLogFileExtension() +
			" will be appended. " +
			"(default: <tempDirectory>/" +
			c.DefaultRawProverLogFile() +
			"." +
			c.ProverLogFileExtension() +
			")",
		rt.Some[ConfigValue[string]](NewDefaultValue(c.DefaultRawProverLogFile())),
		configSingleArgConverter(func(s string) ConfigValue[string] { return NewUserValue(s) }, nil))
	configOpt(p, &c.rawProverArgs, "proverArgs",
		"Command-line arguments which should be forwarded to the prover. " +
			"The expected format is \"<opt> <opt> ... <opt>\", excluding the quotation marks.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.proverConfigArgs, "proverConfigArgs",
		"Configuration options which should be forwarded to the prover. " +
			"The expected format is \"<key>=<val> <key>=<val> ... <key>=<val>\", " +
			"excluding the quotation marks. " +
			"The configuration options given here will override those from Silicon's prover preamble.",
		rt.Some[rt.Map[string, string]](rt.EmptyMap[string, string]()),
		c.smtlibOptionsConverter())
	configOpt(p, &c.assertionMode, "assertionMode",
		"Determines how assertion checks are encoded in SMTLIB. Options are " +
			"'pp' (push-pop) and 'sc' (soft constraints) (default: pp).",
		rt.Some[AssertionMode](PushPop),
		c.assertionModeConverter())
	configOpt(p, &c.splitTimeout, "qpSplitTimeout",
		"Timeout (in ms) used by QP's split algorithm when 1) checking if a chunk " +
			"holds no further permissions, and 2) checking if sufficiently many " +
			"permissions have already been split off.",
		rt.Some[int](500),
		configIntConverter())
	configOpt(p, &c.disableValueMapCaching, "disableValueMapCaching",
		"Disable caching of value maps (context: iterated separating conjunctions).",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.disableISCTriggers, "disableISCTriggers",
		"Don't pick triggers for quantifiers, let the SMT solver do it " +
			"(context: iterated separating conjunctions).",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.disableChunkOrderHeuristics, "disableChunkOrderHeuristics",
		"Disable heuristic ordering of quantified chunks " +
			"(context: iterated separating conjunctions).",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.enablePredicateTriggersOnInhale, "enablePredicateTriggersOnInhale",
		"Emit predicate-based function trigger on each inhale of a " +
			"predicate instance (context: heap-dependent functions).",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.disableCaches, "disableCaches",
		"Disables various caches in Silicon's state.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.disableFunctionUnfoldTrigger, "disableFunctionUnfoldTrigger",
		"Disables automatic triggering of function definitions when unfolding predicates they depend on.",
		rt.Some[bool](false),
		configFlagConverter())
	// DEPRECATED and replaced by exhaleMode.
	configOpt(p, &c.moreCompleteExhale, "enableMoreCompleteExhale",
		"Warning: This option is deprecated. " +
			"Please use 'exhaleMode' instead. " +
			"Enables a more complete exhale version.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.moreJoins, "moreJoins",
		"Decides when to join branches. Options are:\n" +
			JoinMode.HelpText(),
		rt.Some[*rt.EnumValue](JoinMode.Off()),
		configSingleArgConverter(func(mode string) *rt.EnumValue { return configEnumApply(JoinMode.Values(), configToInt(mode)) }, nil))
	configOpt(p, &c.exhaleModeOption, "exhaleMode",
		"Exhale mode. Options are 0 (greedy, default), 1 (more complete exhale), 2 (more complete exhale on demand).",
		rt.None[ExhaleMode](),
		c.exhaleModeConverter())
	configOpt(p, &c.exhaleModeOptionQP, "exhaleModeQP",
		"Exhale mode for quantified permissions. Options are 0 (greedy), " +
			"1 (standard complete exhale, default), 2 (greedy, retrying with the complete exhale on failure). " +
			"The greedy modes also enable tag- and original-condition-based merging of quantified chunks " +
			"during state consolidation.",
		rt.None[ExhaleMode](),
		c.exhaleModeConverter())
	configOpt(p, &c.unsafeWildcardOptimization, "unsafeWildcardOptimization",
		"Simplify wildcard terms in a way that is very very rarely unsafe. See Silicon PR #756 for details.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.numberOfErrorsToReport, "numberOfErrorsToReport",
		"Number of errors per member before the verifier stops. If this number is set to 0, all errors are reported.",
		rt.Some[int](1),
		configIntConverter())
	configOpt(p, &c.stateConsolidationMode, "stateConsolidationMode",
		"One of the following modes:\n" +
			StateConsolidationMode.HelpText(),
		rt.Some[*rt.EnumValue](StateConsolidationMode.Default()),
		configSingleArgConverter(func(mode string) *rt.EnumValue { return configEnumApply(StateConsolidationMode.Values(), configToInt(mode)) }, nil))
	configOpt(p, &c.numberOfParallelVerifiers, "numberOfParallelVerifiers",
		"Number of verifiers (and therefore also prover instances) run in parallel for method verification." +
			"A value of 1 leads to sequential method verification. " +
			"Functions and predicates are always verified sequentially on a separate prover instance. " +
			"Default: " +
			strconv.Itoa(runtime.NumCPU()),
		rt.Some[int](runtime.NumCPU()),
		configIntConverter())
	configOpt(p, &c.parallelizeBranches, "parallelizeBranches",
		"Verify different branches in parallel.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.generateBlockMessages, "generateBlockMessages",
		"Generate a message whenever an execution path reaches a new block, a block fails, " +
			"or a path has finished",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.printTranslatedProgram, "printTranslatedProgram",
		"Print the final program that is going to be verified to stdout.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.printMethodCFGs, "printMethodCFGs",
		"Print a DOT (Graphviz) representation of the CFG of each method to verify to " +
			"a file '<tempDirectory>/<methodName>.dot'.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.logConfig, "logConfig",
		"Path to config file specifying SymbExLogger options",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.reportStateAfter, "reportStateAfter",
		"If Silicon makes no visible progress for approx. n seconds (e.g., because it is waiting for the " +
			"prover to answer a single query), report what it is currently working on, i.e., the statements, " +
			"expressions, and prover queries currently being processed and the branch conditions of the current " +
			"execution path. The report is issued via the reporter, at most once per period without progress. " +
			"Not supported in combination with --parallelizeBranches (default: disabled).",
		rt.None[int](),
		configIntConverter())
	configOpt(p, &c.disableCatchingExceptions, "disableCatchingExceptions",
		"Don't catch exceptions (can be useful for debugging problems with " +
			SiliconObj.Name() +
			")",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.enableBranchconditionReporting, "enableBranchconditionReporting",
		"Report branch conditions (can be useful for assertions that fail on multiple branches)",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.setAxiomatizationFile, "setAxiomatizationFile",
		"Source file with set axiomatisation. If omitted, built-in one is used.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.multisetAxiomatizationFile, "multisetAxiomatizationFile",
		"Source file with multiset axiomatisation. If omitted, built-in one is used.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.sequenceAxiomatizationFile, "sequenceAxiomatizationFile",
		"Source file with sequence axiomatisation. If omitted, built-in one is used.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.mapAxiomatizationFile, "mapAxiomatizationFile",
		"Source file with map axiomatisation. If omitted, built-in one is used.",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.useOldAxiomatization, "useOldAxiomatization",
		"Use Silicon's old axiomatization for sequences, sets, and multisets, " +
			"instead of the newer one shared with Carbon.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.disableHavocHack407, "disableHavocHack407",
		"A Viper method call to " +
			Executor.Hack407_havoc_all_resources_method_name("R") +
			", where R is a field or predicate, results " +
			"in Silicon havocking all instances of R. See also Silicon issue #407.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.conditionalizePermissions, "conditionalizePermissions",
		"Potentially reduces the number of symbolic execution paths, by conditionalising " +
			"permission expressions. E.g. rewrite \"b ==> acc(x.f, p)\" to \"acc(x.f, b ? p : none)\"." +
			"This is an experimental feature; report problems if you observe any.",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.alternativeFunctionVerificationOrder, "alternativeFunctionVerificationOrder",
		"Calculate the order in which functions are verified and function axioms become available in an " +
			"alternative way that takes dependencies between functions through predicate unfoldings into account. " +
			"This is more complete in some cases (see Silicon issue #355) but less complete in others (see test " +
			"all/issues/silicon/unofficial007).",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.prover, "prover",
		"One of the provers " +
			Z3ProverStdIOObj.Name() +
			", " +
			Cvc5ProverStdIOObj.Name() +
			", " +
			Z3ProverAPIObj.Name() +
			". " +
			"(default: " +
			Z3ProverStdIOObj.Name() +
			").",
		rt.Some[string](Z3ProverStdIOObj.Name()),
		configStringConverter())
	configOpt(p, &c.enableDebugging, "enableDebugging",
		"Enable debugging mode",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.enableUnsatCores, "enableUnsatCores",
		"Name all assertions sent to the prover and retrieve (but discard) the UNSAT core after each successful " +
			"proof. The cores are not reported. Useful for evaluating the overhead of this feature in an isolated manner. " +
			"Requires the prover argument unsat-core=true.",
		rt.Some[bool](false),
		configFlagConverter())
	// For benchmarking and testing purposes one can also use the command `computeGraphOnly` that enables dep analysis
	// and computes the final dependency graph but does not run any graph queries.
	configOpt(p, &c.dependencyAnalysis, "dependencyAnalysis",
		"Enable dependency analysis and set the commands (separated by ;) to be executed after verification. " +
			"The available commands are `interactive` and all commands supported by the interactive CLI tool",
		rt.None[string](),
		configStringConverter())
	configOpt(p, &c.enableDependencyAnalysisDebugging, "enableDependencyAnalysisDebugging",
		"Enable debugging for the verification dependency analysis",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.disableInfeasiblePaths, "disableInfeasiblePaths",
		"This flag makes the dependency analysis faster by skipping the analysis of infeasible paths, but it may produce unsound results " +
			"where the dependencies of a proof obligation in an infeasible branch are not completely listed",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.simplifyOnConsume, "simplifyOnConsume",
		"Simplify mask on consume in maskHeapMode",
		rt.Some[bool](false),
		configFlagConverter())
	configOpt(p, &c.maskHeapMode, "maskHeapMode",
		"Use total heap encoding with mask and heap maps",
		rt.Some[bool](false),
		configFlagConverter())
}

// DisableSubsumption is val disableSubsumption, option --disableSubsumption.
func (c *Config) DisableSubsumption() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.disableSubsumption)
    }
    return c.disableSubsumption
}

// IncludeMethods is val includeMethods, option --includeMethods.
func (c *Config) IncludeMethods() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.includeMethods)
    }
    return c.includeMethods
}

// ExcludeMethods is val excludeMethods, option --excludeMethods.
func (c *Config) ExcludeMethods() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.excludeMethods)
    }
    return c.excludeMethods
}

// ReportReasonUnknown is val reportReasonUnknown, option --reportReasonUnknown.
func (c *Config) ReportReasonUnknown() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.reportReasonUnknown)
    }
    return c.reportReasonUnknown
}

// RecursivePredicateUnfoldings is val recursivePredicateUnfoldings, option --recursivePredicateUnfoldings.
func (c *Config) RecursivePredicateUnfoldings() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.recursivePredicateUnfoldings)
    }
    return c.recursivePredicateUnfoldings
}

// DisableShortCircuitingEvaluations is val disableShortCircuitingEvaluations, option --disableShortCircuitingEvaluations.
func (c *Config) DisableShortCircuitingEvaluations() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.disableShortCircuitingEvaluations)
    }
    return c.disableShortCircuitingEvaluations
}

// EnableSimplifiedUnfolds is val enableSimplifiedUnfolds, option --enableSimplifiedUnfolds.
func (c *Config) EnableSimplifiedUnfolds() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.previous.enableSimplifiedUnfolds)
    }
    return c.enableSimplifiedUnfolds
}

// LogLevel is val logLevel, option --logLevel.
func (c *Config) LogLevel() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.previous.logLevel)
    }
    return c.logLevel
}

// Logger is val logger, option -L.
func (c *Config) Logger() rt.Map[string, string] { c.requireOrdinaryConfigProjection(); return c.logger }

// Timeout is val timeout, option --timeout.
func (c *Config) Timeout() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.timeout)
    }
    return c.timeout
}

// AssertTimeout is val assertTimeout, option --assertTimeout.
func (c *Config) AssertTimeout() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.assertTimeout)
    }
    return c.assertTimeout
}

// CheckTimeout is val checkTimeout, option --checkTimeout.
func (c *Config) CheckTimeout() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.checkTimeout)
    }
    return c.checkTimeout
}

// DisableNL is val disableNL, option --disableNL.
func (c *Config) DisableNL() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.disableNL)
    }
    return c.disableNL
}

// PushTimeout is val pushTimeout, option --pushTimeout.
func (c *Config) PushTimeout() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.pushTimeout)
    }
    return c.pushTimeout
}

// ProverEnableTimeBounds is val proverEnableTimeBounds, option --proverEnableTimeBounds.
func (c *Config) ProverEnableTimeBounds() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.proverEnableTimeBounds)
    }
    return c.proverEnableTimeBounds
}

// Z3ResourcesPerMillisecond is val z3ResourcesPerMillisecond, option --z3ResourcesPerMillisecond.
func (c *Config) Z3ResourcesPerMillisecond() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.z3ResourcesPerMillisecond)
    }
    return c.z3ResourcesPerMillisecond
}

// Cvc5ResourcesPerMillisecond is val cvc5ResourcesPerMillisecond, option --cvc5ResourcesPerMillisecond.
func (c *Config) Cvc5ResourcesPerMillisecond() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.timeout.cvc5ResourcesPerMillisecond)
    }
    return c.cvc5ResourcesPerMillisecond
}

// ProverRandomizeSeeds is val proverRandomizeSeeds, option --proverRandomizeSeeds.
func (c *Config) ProverRandomizeSeeds() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.proverRandomizeSeeds)
    }
    return c.proverRandomizeSeeds
}

// TempDirectory is val tempDirectory, option --tempDirectory.
func (c *Config) TempDirectory() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.tempDirectory)
    }
    return c.tempDirectory
}

// EnableTempDirectory is val enableTempDirectory, option --enableTempDirectory.
func (c *Config) EnableTempDirectory() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.timeout.enableTempDirectory)
    }
    return c.enableTempDirectory
}

// ProverConfigArgs is val proverConfigArgs, option --proverConfigArgs.
func (c *Config) ProverConfigArgs() silver.ScallopOption[rt.Map[string, string]] { c.requireOrdinaryConfigProjection(); return c.proverConfigArgs }

// AssertionMode is val assertionMode, option --assertionMode.
func (c *Config) AssertionMode() silver.ScallopOption[AssertionMode] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.assertionMode)
    }
    return c.assertionMode
}

// SplitTimeout is val splitTimeout, option --qpSplitTimeout.
func (c *Config) SplitTimeout() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.prover.splitTimeout)
    }
    return c.splitTimeout
}

// DisableValueMapCaching is val disableValueMapCaching, option --disableValueMapCaching.
func (c *Config) DisableValueMapCaching() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.disableValueMapCaching)
    }
    return c.disableValueMapCaching
}

// DisableISCTriggers is val disableISCTriggers, option --disableISCTriggers.
func (c *Config) DisableISCTriggers() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.disableISCTriggers)
    }
    return c.disableISCTriggers
}

// DisableChunkOrderHeuristics is val disableChunkOrderHeuristics, option --disableChunkOrderHeuristics.
func (c *Config) DisableChunkOrderHeuristics() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.disableChunkOrderHeuristics)
    }
    return c.disableChunkOrderHeuristics
}

// EnablePredicateTriggersOnInhale is val enablePredicateTriggersOnInhale, option --enablePredicateTriggersOnInhale.
func (c *Config) EnablePredicateTriggersOnInhale() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.enablePredicateTriggersOnInhale)
    }
    return c.enablePredicateTriggersOnInhale
}

// DisableCaches is val disableCaches, option --disableCaches.
func (c *Config) DisableCaches() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.disableCaches)
    }
    return c.disableCaches
}

// DisableFunctionUnfoldTrigger is val disableFunctionUnfoldTrigger, option --disableFunctionUnfoldTrigger.
func (c *Config) DisableFunctionUnfoldTrigger() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.disableFunctionUnfoldTrigger)
    }
    return c.disableFunctionUnfoldTrigger
}

// MoreCompleteExhale is val moreCompleteExhale, option --enableMoreCompleteExhale.
func (c *Config) MoreCompleteExhale() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.prover.moreCompleteExhale)
    }
    return c.moreCompleteExhale
}

// MaskHeapMode is val maskHeapMode, option --maskHeapMode.
func (c *Config) MaskHeapMode() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().validations.prover.sourceMaskHeapMode()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.maskHeapMode unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.maskHeapMode
}

// SimplifyOnConsume is val simplifyOnConsume, option --simplifyOnConsume.
func (c *Config) SimplifyOnConsume() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        option,known:=c.sourceDirectBoundOwner().validations.prover.sourceSimplifyOnConsume()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.simplifyOnConsume unavailable"}) }
        return silver.ScopedSourceScallopValueView(option)
    }
    return c.simplifyOnConsume
}

// MoreJoins is val moreJoins, option --moreJoins.
func (c *Config) MoreJoins() silver.ScallopOption[*rt.EnumValue] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.enums.moreJoins)
    }
    return c.moreJoins
}

// ExhaleModeOption is val exhaleModeOption, option --exhaleMode.
func (c *Config) ExhaleModeOption() silver.ScallopOption[ExhaleMode] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.enums.exhaleModeOption)
    }
    return c.exhaleModeOption
}

// ExhaleModeOptionQP is val exhaleModeOptionQP, option --exhaleModeQP.
func (c *Config) ExhaleModeOptionQP() silver.ScallopOption[ExhaleMode] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.enums.exhaleModeOptionQP)
    }
    return c.exhaleModeOptionQP
}

// UnsafeWildcardOptimization is val unsafeWildcardOptimization, option --unsafeWildcardOptimization.
func (c *Config) UnsafeWildcardOptimization() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.enums.unsafeWildcardOptimization)
    }
    return c.unsafeWildcardOptimization
}

// NumberOfErrorsToReport is val numberOfErrorsToReport, option --numberOfErrorsToReport.
func (c *Config) NumberOfErrorsToReport() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.enums.numberOfErrorsToReport)
    }
    return c.numberOfErrorsToReport
}

// StateConsolidationMode is val stateConsolidationMode, option --stateConsolidationMode.
func (c *Config) StateConsolidationMode() silver.ScallopOption[*rt.EnumValue] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.enums.stateConsolidationMode)
    }
    return c.stateConsolidationMode
}

// NumberOfParallelVerifiers is val numberOfParallelVerifiers, option --numberOfParallelVerifiers.
func (c *Config) NumberOfParallelVerifiers() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.parallel.numberOfParallelVerifiers)
    }
    return c.numberOfParallelVerifiers
}

// ParallelizeBranches is val parallelizeBranches, option --parallelizeBranches.
func (c *Config) ParallelizeBranches() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.parallel.parallelizeBranches)
    }
    return c.parallelizeBranches
}

// GenerateBlockMessages is val generateBlockMessages, option --generateBlockMessages.
func (c *Config) GenerateBlockMessages() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.parallel.generateBlockMessages)
    }
    return c.generateBlockMessages
}

// PrintTranslatedProgram is val printTranslatedProgram, option --printTranslatedProgram.
func (c *Config) PrintTranslatedProgram() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.parallel.printTranslatedProgram)
    }
    return c.printTranslatedProgram
}

// PrintMethodCFGs is val printMethodCFGs, option --printMethodCFGs.
func (c *Config) PrintMethodCFGs() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.parallel.printMethodCFGs)
    }
    return c.printMethodCFGs
}

// LogConfig is val logConfig, option --logConfig.
func (c *Config) LogConfig() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.parallel.logConfig)
    }
    return c.logConfig
}

// ReportStateAfter is val reportStateAfter, option --reportStateAfter.
func (c *Config) ReportStateAfter() silver.ScallopOption[int] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopIntValueView(c.sourceDirectBoundOwner().validations.parallel.reportStateAfter)
    }
    return c.reportStateAfter
}

// DisableCatchingExceptions is val disableCatchingExceptions, option --disableCatchingExceptions.
func (c *Config) DisableCatchingExceptions() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.disableCatchingExceptions)
    }
    return c.disableCatchingExceptions
}

// EnableBranchconditionReporting is val enableBranchconditionReporting, option --enableBranchconditionReporting.
func (c *Config) EnableBranchconditionReporting() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.enableBranchconditionReporting)
    }
    return c.enableBranchconditionReporting
}

// SetAxiomatizationFile is val setAxiomatizationFile, option --setAxiomatizationFile.
func (c *Config) SetAxiomatizationFile() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.setAxiomatizationFile)
    }
    return c.setAxiomatizationFile
}

// MultisetAxiomatizationFile is val multisetAxiomatizationFile, option --multisetAxiomatizationFile.
func (c *Config) MultisetAxiomatizationFile() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.multisetAxiomatizationFile)
    }
    return c.multisetAxiomatizationFile
}

// SequenceAxiomatizationFile is val sequenceAxiomatizationFile, option --sequenceAxiomatizationFile.
func (c *Config) SequenceAxiomatizationFile() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.sequenceAxiomatizationFile)
    }
    return c.sequenceAxiomatizationFile
}

// MapAxiomatizationFile is val mapAxiomatizationFile, option --mapAxiomatizationFile.
func (c *Config) MapAxiomatizationFile() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.mapAxiomatizationFile)
    }
    return c.mapAxiomatizationFile
}

// UseOldAxiomatization is val useOldAxiomatization, option --useOldAxiomatization.
func (c *Config) UseOldAxiomatization() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.useOldAxiomatization)
    }
    return c.useOldAxiomatization
}

// DisableHavocHack407 is val disableHavocHack407, option --disableHavocHack407.
func (c *Config) DisableHavocHack407() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.disableHavocHack407)
    }
    return c.disableHavocHack407
}

// ConditionalizePermissions is val conditionalizePermissions, option --conditionalizePermissions.
func (c *Config) ConditionalizePermissions() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.conditionalizePermissions)
    }
    return c.conditionalizePermissions
}

// AlternativeFunctionVerificationOrder is val alternativeFunctionVerificationOrder, option --alternativeFunctionVerificationOrder.
func (c *Config) AlternativeFunctionVerificationOrder() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.reporting.alternativeFunctionVerificationOrder)
    }
    return c.alternativeFunctionVerificationOrder
}

// Prover is val prover, option --prover.
func (c *Config) Prover() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.final.prover)
    }
    return c.prover
}

// EnableDebugging is val enableDebugging, option --enableDebugging.
func (c *Config) EnableDebugging() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.final.enableDebugging)
    }
    return c.enableDebugging
}

// EnableUnsatCores is val enableUnsatCores, option --enableUnsatCores.
func (c *Config) EnableUnsatCores() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.final.enableUnsatCores)
    }
    return c.enableUnsatCores
}

// DependencyAnalysis is val dependencyAnalysis, option --dependencyAnalysis.
func (c *Config) DependencyAnalysis() silver.ScallopOption[string] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.final.dependencyAnalysis)
    }
    return c.dependencyAnalysis
}

// EnableDependencyAnalysisDebugging is val enableDependencyAnalysisDebugging, option --enableDependencyAnalysisDebugging.
func (c *Config) EnableDependencyAnalysisDebugging() silver.ScallopOption[bool] {
    if c!=nil && c.sourceDirect!=nil {
        return silver.ScopedSourceScallopValueView(c.sourceDirectBoundOwner().validations.final.enableDependencyAnalysisDebugging)
    }
    return c.enableDependencyAnalysisDebugging
}

/* Derived configuration values */

// rawCombinedSaturationTimeoutWeights: private lazy val rawCombinedSaturationTimeoutWeights
func (c *Config) rawCombinedSaturationTimeoutWeights() *ProverSaturationTimeoutWeights {
    if c!=nil && c.sourceDirect!=nil { c.sourceDirectBoundOwner() }
 if c.sourceSaturation!=nil{v,k:=sourceConfigRawSaturationWeights(c,c.sourceSaturation);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config raw saturation weights unavailable"})};return v}
	return c.rawCombinedSaturationTimeoutWeights_.Get(func() *ProverSaturationTimeoutWeights {
		return c.rawProverSaturationTimeoutWeights.Apply()
	})
}

// ProverSaturationTimeouts is the nested object proverSaturationTimeouts.
//
// ATTENTION: Don't access the effective weights before the configuration objects has been
// properly initialised, i.e. before `this.verify` has been invoked.
func (c *Config) ProverSaturationTimeouts() *ProverSaturationTimeoutsT {
    if c!=nil && c.sourceDirect!=nil { c.sourceDirectBoundOwner() }
 if c.sourceSaturation!=nil{v,k:=sourceConfigSaturationModule(c,c.sourceSaturation);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config saturation module unavailable"})};return v}
	return c.proverSaturationTimeouts.Get(func() *ProverSaturationTimeoutsT { return newProverSaturationTimeoutsT(c) })
}

// OutputProverLog: lazy val outputProverLog: Boolean
//
// silver.ScallopOption.IsSupplied also holds for defaulted options, so the parser is asked instead.
func (c *Config) OutputProverLog() bool {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        value,known:=owner.sourceOutputProverLog()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.OutputProverLog unavailable"}) }
        return value
    }
	return c.outputProverLog.Get(func() bool {
		return c.parser.isSupplied("enableTempDirectory") || c.parser.isSupplied("proverLogFile")
	})
}

// Z3Exe: lazy val z3Exe: String
func (c *Config) Z3Exe() string { c.requireOrdinaryConfigProjection();
	return c.z3Exe.Get(func() string {
		isWindows := runtime.GOOS == "windows"

		return c.rawZ3Exe.ToOption().GetOrElse(func() string {
			if exe, ok := os.LookupEnv(Z3ProverStdIOObj.ExeEnvironmentalVariable()); ok {
				return exe
			}
			filename := "z3"
			separator := ":"
			if isWindows {
				filename += ".exe"
				separator = ";"
			}
			path, ok := os.LookupEnv("PATH")
			if !ok {
				panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.lang.NullPointerException", "PATH is not set")})
			}
			for _, dirname := range configJavaSplit(path, separator) {
				if p := rt.NewPath(dirname, filename); p.Exists() {
					return p.String()
				}
			}
			return filename
		})
	})
}

// Cvc5Exe: lazy val cvc5Exe: String
func (c *Config) Cvc5Exe() string { c.requireOrdinaryConfigProjection();
	return c.cvc5Exe.Get(func() string {
		isWindows := runtime.GOOS == "windows"

		return c.rawCvc5Exe.ToOption().GetOrElse(func() string {
			if exe, ok := os.LookupEnv(Cvc5ProverStdIOObj.ExeEnvironmentalVariable()); ok {
				return exe
			}
			if isWindows {
				return "cvc5.exe"
			}
			return "cvc5"
		})
	})
}

// DefaultRawProverLogFile: val defaultRawProverLogFile = "logfile"
func (c *Config) DefaultRawProverLogFile() string {
    if c!=nil && c.sourceDirect!=nil { return c.sourceDirectBoundOwner().validations.executable.defaultRawProverLogFile }
    return "logfile"
}

// ProverLogFileExtension: val proverLogFileExtension = "smt2"
func (c *Config) ProverLogFileExtension() string {
    if c!=nil && c.sourceDirect!=nil { return c.sourceDirectBoundOwner().validations.executable.proverLogFileExtension }
    return "smt2"
}

// GetProverLogfile: def getProverLogfile(suffix: String = "", rawLogFile: ConfigValue[String]): Path
func (c *Config) GetProverLogfile(suffix string, rawLogFile ConfigValue[string]) *rt.Path { c.requireOrdinaryConfigProjection();
	switch x := rawLogFile.(type) {
	case *UserValue[string]:
		logfile := x.Value()
		switch strings.ToLower(logfile) {
		case "$infile":
			// Upstream also throws here: the prover is started before the input file is known.
			panic(rt.NewRuntimeException("Implementation missing"))
		default:
			return rt.NewPath(fmt.Sprintf("%s-%s.%s", logfile, suffix, c.ProverLogFileExtension()))
		}
	case *DefaultValue[string]:
		return rt.NewPath(c.TempDirectory().Apply(),
			fmt.Sprintf("%s-%s.%s", c.DefaultRawProverLogFile(), suffix, c.ProverLogFileExtension()))
	default:
		panic(rt.NewMatchError(rawLogFile))
	}
}

// ProverLogFile: def proverLogFile(suffix: String = ""): Path
func (c *Config) ProverLogFile(suffix string) *rt.Path { c.requireOrdinaryConfigProjection();
	return c.GetProverLogfile(suffix, c.rawProverLogFile.Apply())
}

// ProverArgs: lazy val proverArgs: Option[String]
func (c *Config) ProverArgs() rt.Option[string] { c.requireOrdinaryConfigProjection();
	return c.proverArgs.Get(func() rt.Option[string] { return c.rawProverArgs.ToOption() })
}

var configProverTimeoutArg = regexp.MustCompile(`-t:(\d+)`)

// ProverTimeout: lazy val proverTimeout: Int
func (c *Config) ProverTimeout() int { c.requireOrdinaryConfigProjection();
	return c.proverTimeout.Get(func() int {
		for _, e := range c.ProverConfigArgs().Apply().Entries() {
			k, v := e.F1, e.F2
			if strings.ToLower(k) == "timeout" && strings.IndexFunc(v, func(r rune) bool { return !unicode.IsDigit(r) }) < 0 {
				return configToInt(v)
			}
		}
		if args, ok := c.ProverArgs().Unpack(); ok {
			if m := configProverTimeoutArg.FindStringSubmatch(args); m != nil {
				return configToInt(m[1])
			}
		}
		return 0
	})
}

// UseFlyweight: lazy val useFlyweight: Boolean
func (c *Config) UseFlyweight() bool {
    if c!=nil && c.sourceDirect!=nil { c.sourceDirectBoundOwner() }
 if c.sourceFlyweight!=nil{v,k:=sourceConfigUseFlyweight(c,c.sourceFlyweight);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.useFlyweight unavailable"})};return v}
	return c.useFlyweight.Get(func() bool { return c.Prover().Apply() == "Z3-API" })
}

// MapCache: def mapCache[A](opt: Option[A]): Option[A]
func (c *Config) MapCache[A any](opt rt.Option[A]) rt.Option[A] { c.requireOrdinaryConfigProjection();
	if opt.IsDefined() && c.DisableCaches().Apply() {
		return rt.None[A]()
	}
	return opt
}

// ExhaleMode: lazy val exhaleMode: ExhaleMode
func (c *Config) ExhaleMode() ExhaleMode {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        value,known:=owner.sourceExhaleMode()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.ExhaleMode unavailable"}) }
        return value
    }
	return c.exhaleMode.Get(func() ExhaleMode {
		if c.exhaleModeOption.IsDefined() {
			return c.exhaleModeOption.Apply()
		} else if c.moreCompleteExhale.Apply() {
			return MoreComplete
		}
		return Greedy
	})
}

// ExhaleModeQP: lazy val exhaleModeQP: ExhaleMode
func (c *Config) ExhaleModeQP() ExhaleMode {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        value,known:=owner.sourceExhaleModeQP()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.ExhaleModeQP unavailable"}) }
        return value
    }
	return c.exhaleModeQP.Get(func() ExhaleMode {
		if c.exhaleModeOptionQP.IsDefined() {
			return c.exhaleModeOptionQP.Apply()
		}
		return MoreComplete
	})
}

// IsDependencyAnalysisEnabled: lazy val isDependencyAnalysisEnabled: Boolean
//
// Whether the dependency analysis is enabled overall. See Decider#isDependencyAnalysisEnabledForMember for the
// per-member flag.
func (c *Config) IsDependencyAnalysisEnabled() bool {
    if c!=nil && c.sourceDirect!=nil { c.sourceDirectBoundOwner() }
 if c.sourceDependency!=nil{v,k:=sourceConfigDependencyEnabled(c,c.sourceDependency);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config dependency flag unavailable"})};return v}
	return c.isDependencyAnalysisEnabled.Get(func() bool { return c.dependencyAnalysis.IsDefined() })
}

// DependencyAnalysisOptions: lazy val dependencyAnalysisOptions: DependencyAnalysisOptions
func (c *Config) DependencyAnalysisOptions() *DependencyAnalysisOptions {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        value,known:=owner.sourceDependencyAnalysisOptions(owner.nativeBinding.dependencyOptionsCompanion)
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.dependencyAnalysisOptions unavailable"}) }
        return value
    }
	return c.dependencyAnalysisOptions.Get(func() *DependencyAnalysisOptions {
		return NewDependencyAnalysisOptions(c.enableDependencyAnalysisDebugging.Apply())
	})
}

// AnalyzeInfeasiblePaths: lazy val analyzeInfeasiblePaths: Boolean
//
// If true, verification always steps through all paths; even if provably infeasible. Might have a huge performance penalty!
// Note: analyzeInfeasiblePaths might be used independent of the dependency analysis but this has not been tested yet.
func (c *Config) AnalyzeInfeasiblePaths() bool {
    if c!=nil && c.sourceDirect!=nil {
        owner:=c.sourceDirectBoundOwner()
        value,known:=owner.sourceAnalyzeInfeasiblePaths()
        if !known { panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config.AnalyzeInfeasiblePaths unavailable"}) }
        return value
    }
	return c.analyzeInfeasiblePaths.Get(func() bool {
		return c.dependencyAnalysis.IsDefined() && !c.disableInfeasiblePaths.Apply()
	})
}

/* Option validation (trailing file argument is validated by parent class) */

// addValidation registers a validation; they run in registration order and the first failure is reported.
func (c *Config) addValidation(fn func() rt.Either[string, struct{}]) {
    c.requireOrdinaryConfigProjection()
	c.validations = append(c.validations, fn)
}

// validateFileOpt is the parent's protected def validateFileOpt(option: ScallopOption[String]): Unit.
func (c *Config) validateFileOpt(name string, option *silver.ScallopOption[string]) { c.requireOrdinaryConfigProjection();
	c.addValidation(func() rt.Either[string, struct{}] {
		if filepath, ok := option.ToOption().Unpack(); ok {
			return c.ValidateFileOpt(name, filepath)
		}
		return configValid()
	})
}

// configValid and configInvalid are Right(()) and Left(message) of the validations.
func configValid() rt.Either[string, struct{}] {
	return rt.Right[string, struct{}](struct{}{})
}

func configInvalid(format string, args ...any) rt.Either[string, struct{}] {
	return rt.Left[string, struct{}](fmt.Sprintf(format, args...))
}

// defineValidations performs the validateOpt, validate and validateFileOpt calls, in source order.
func (c *Config) defineValidations() { c.requireOrdinaryConfigProjection();
	type result = rt.Either[string, struct{}]

	// validateOpt(file, ignoreFile) of the parent class
	c.addValidation(func() result { return c.ValidateOptFileIgnoreFile() })

	// validateOpt(prover)
	c.addValidation(func() result {
		prover := c.prover.ToOption()
		if prover.Contains(Z3ProverStdIOObj.Name()) || prover.Contains(Cvc5ProverStdIOObj.Name()) || prover.Contains(Z3ProverAPIObj.Name()) {
			return configValid()
		}
		return configInvalid("Unknown prover '%s' provided. Expected one of %s, %s, %s.",
			rt.Str(prover), Z3ProverStdIOObj.Name(), Cvc5ProverStdIOObj.Name(), Z3ProverAPIObj.Name())
	})

	// validateOpt(timeout)
	c.addValidation(func() result {
		if n, ok := c.timeout.ToOption().Unpack(); ok && n < 0 {
			return configInvalid("Timeout must be non-negative, but %d was provided", n)
		}
		return configValid()
	})

	// validateOpt(ideModeAdvanced, parallelizeBranches)
	c.addValidation(func() result {
		ideModeAdvanced, parallelizeBranches := c.IdeModeAdvanced().ToOption(), c.parallelizeBranches.ToOption()
		switch {
		case ideModeAdvanced.Contains(false):
			return configValid()
		case parallelizeBranches.Contains(false):
			return configValid()
		case ideModeAdvanced.Contains(true) && parallelizeBranches.Contains(true):
			return configInvalid("Option ideModeAdvanced is not supported in combination with parallelizeBranches")
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected combination: (%s,%s)", rt.Str(ideModeAdvanced), rt.Str(parallelizeBranches))))
		}
	})

	// validate(reportStateAfter)
	c.addValidation(func() result {
		if n, ok := c.reportStateAfter.ToOption().Unpack(); ok && n <= 0 {
			return configInvalid("Option reportStateAfter must be positive, but %d was provided", n)
		}
		return configValid()
	})

	// validateOpt(reportStateAfter, parallelizeBranches)
	c.addValidation(func() result {
		if c.reportStateAfter.IsDefined() && c.parallelizeBranches.ToOption().Contains(true) {
			return configInvalid("Option reportStateAfter is not supported in combination with parallelizeBranches")
		}
		return configValid()
	})

	// validateOpt(disableNL, prover)
	c.addValidation(func() result {
		n := c.prover.ToOption()
		if c.disableNL.ToOption().Contains(true) && !n.Contains(Z3ProverStdIOObj.Name()) && !n.Contains(Z3ProverAPIObj.Name()) {
			return configInvalid("Option disableNL is only supported with Z3")
		}
		return configValid()
	})

	// validateOpt(counterexample, moreCompleteExhale, exhaleModeOption)
	c.addValidation(func() result {
		counterexample := c.Counterexample()
		moreCompleteExhale := c.moreCompleteExhale.ToOption()
		mode, hasMode := c.exhaleModeOption.ToOption().Unpack()
		switch {
		case counterexample.IsDefined() && moreCompleteExhale.Contains(false) && !hasMode,
			counterexample.IsDefined() && moreCompleteExhale.IsDefined() && hasMode && mode == ExhaleMode(Greedy):
			return configInvalid("Option counterexample requires setting exhaleMode to 1 (more complete exhale)")
		case moreCompleteExhale.Contains(true) && hasMode && mode != ExhaleMode(MoreComplete):
			return configInvalid("Contradictory values given for options enableMoreCompleteExhale and exhaleMode")
		default:
			return configValid()
		}
	})

	// validateOpt(simplifyOnConsume, maskHeapMode)
	c.addValidation(func() result {
		if c.simplifyOnConsume.ToOption().Contains(true) && !c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option simplifyOnConsume is only supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(counterexample, maskHeapMode)
	c.addValidation(func() result {
		if c.Counterexample().IsDefined() && c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option counterexample is not supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(exhaleModeOption, maskHeapMode)
	c.addValidation(func() result {
		if c.exhaleModeOption.IsDefined() && c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option exhaleMode is not supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(exhaleModeOptionQP, maskHeapMode)
	c.addValidation(func() result {
		if c.exhaleModeOptionQP.IsDefined() && c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option exhaleModeQP is not supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(moreCompleteExhale, maskHeapMode)
	c.addValidation(func() result {
		if c.moreCompleteExhale.ToOption().Contains(true) && c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option enableMoreCompleteExhale is not supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(enableDebugging, maskHeapMode)
	c.addValidation(func() result {
		if c.enableDebugging.ToOption().Contains(true) && c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option enableDebugging is not supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(enablePredicateTriggersOnInhale, maskHeapMode)
	c.addValidation(func() result {
		if c.enablePredicateTriggersOnInhale.ToOption().Contains(true) && c.maskHeapMode.ToOption().Contains(true) {
			return configInvalid("Option enablePredicateTriggersOnInhale has no effect in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(stateConsolidationMode, maskHeapMode)
	c.addValidation(func() result {
		if m, ok := c.stateConsolidationMode.ToOption().Unpack(); ok && c.maskHeapMode.ToOption().Contains(true) && m != StateConsolidationMode.Default() {
			return configInvalid("Option stateConsolidationMode is not supported in combination with maskHeapMode")
		}
		return configValid()
	})

	// validateOpt(numberOfParallelVerifiers)
	c.addValidation(func() result {
		if n, ok := c.numberOfParallelVerifiers.ToOption().Unpack(); ok && n <= 0 {
			return configInvalid("Number of parallel verifiers must be positive, but %d was provided", n)
		}
		return configValid()
	})

	c.validateFileOpt("logConfig", &c.logConfig)
	c.validateFileOpt("setAxiomatizationFile", &c.setAxiomatizationFile)
	c.validateFileOpt("multisetAxiomatizationFile", &c.multisetAxiomatizationFile)
	c.validateFileOpt("sequenceAxiomatizationFile", &c.sequenceAxiomatizationFile)

	// validateOpt(dependencyAnalysis, parallelizeBranches)
	// The Scala match is not exhaustive: (None, Some(true)) throws a MatchError.
	c.addValidation(func() result {
		dam, parallelizeBranches := c.dependencyAnalysis.ToOption(), c.parallelizeBranches.ToOption()
		switch {
		case dam.IsDefined() && parallelizeBranches.Contains(true):
			return configInvalid("Option dependencyAnalysis is not supported in combination with parallelizeBranches")
		case parallelizeBranches.Contains(false):
			return configValid()
		default:
			panic(rt.NewMatchError(rt.Tuple2[rt.Option[string], rt.Option[bool]]{F1: dam, F2: parallelizeBranches}))
		}
	})

	// validateOpt(dependencyAnalysis, maskHeapMode)
	// The Scala match is not exhaustive: (None, Some(true)) throws a MatchError.
	c.addValidation(func() result {
		dam, maskHeapMode := c.dependencyAnalysis.ToOption(), c.maskHeapMode.ToOption()
		switch {
		case dam.IsDefined() && maskHeapMode.Contains(true):
			return configInvalid("Option dependencyAnalysis is not supported in combination with maskHeapMode")
		case maskHeapMode.Contains(false):
			return configValid()
		default:
			panic(rt.NewMatchError(rt.Tuple2[rt.Option[string], rt.Option[bool]]{F1: dam, F2: maskHeapMode}))
		}
	})

	// validateOpt(dependencyAnalysis, assertionMode)
	c.addValidation(func() result {
		if !c.dependencyAnalysis.IsDefined() {
			return configValid()
		}
		if m, ok := c.assertionMode.ToOption().Unpack(); ok && m == AssertionMode(PushPop) {
			return configValid()
		}
		return configInvalid("Option dependencyAnalysis is only supported in combination with assertionMode PushPop")
	})

	// validateOpt(rawProverArgs, dependencyAnalysis)
	c.addValidation(func() result {
		if !c.dependencyAnalysis.IsDefined() {
			return configValid()
		}
		if args, ok := c.rawProverArgs.ToOption().Unpack(); ok &&
			strings.Contains(strings.ToLower(args), "proof=true") && strings.Contains(strings.ToLower(args), "unsat-core=true") {
			return configValid()
		}
		return configInvalid("Option dependencyAnalysis requires proverArgs with \"proof=true unsat-core=true\"")
	})

	// validateOpt(rawProverArgs, enableUnsatCores)
	c.addValidation(func() result {
		if !c.enableUnsatCores.ToOption().Contains(true) {
			return configValid()
		}
		if args, ok := c.rawProverArgs.ToOption().Unpack(); ok && strings.Contains(strings.ToLower(args), "unsat-core=true") {
			return configValid()
		}
		return configInvalid("Option enableUnsatCores requires proverArgs with \"unsat-core=true\"")
	})

	// validateOpt(prover, enableUnsatCores)
	c.addValidation(func() result {
		if c.enableUnsatCores.ToOption().Contains(true) && !c.prover.ToOption().Contains(Z3ProverStdIOObj.Name()) {
			return configInvalid("Option enableUnsatCores is only supported with %s", Z3ProverStdIOObj.Name())
		}
		return configValid()
	})

	// validateOpt(prover, dependencyAnalysis)
	c.addValidation(func() result {
		if !c.prover.ToOption().Contains(Z3ProverStdIOObj.Name()) && c.dependencyAnalysis.IsDefined() {
			return configInvalid("Dependency analysis is only supported with %s", Z3ProverStdIOObj.Name())
		}
		return configValid()
	})

	// validateOpt(disableInfeasiblePaths, dependencyAnalysis)
	c.addValidation(func() result {
		if c.disableInfeasiblePaths.ToOption().Contains(true) && !c.dependencyAnalysis.IsDefined() {
			return configInvalid("The disableInfeasiblePaths is currently only supported in combination with dependencyAnalysis")
		}
		return configValid()
	})
}

/* Nested classes and objects of class Config */

// ProverSaturationTimeoutWeights is the case class
//
//	ProverSaturationTimeoutWeights(afterPreamble: Float = 1,
//	                               afterContract: Float = 0.5f,
//	                               afterUnfold: Float = 0.4f,
//	                               afterInhale: Float = 0,
//	                               beforeRepetition: Float = 0)
//
// Attention: Update companion object if number of weights changes!
// Saturations that happen at most once per program or member (after the preamble, after inhaling a member's
// precondition) are enabled by default. Most of those that happen per statement (inhale, method call, loop, ...)
// or even more often are disabled by default, since they can be prohibitively expensive for programs with many
// such statements, e.g. programs generated by frontends. Saturating after unfolds is the exception: it pays off
// on the test corpus.
type ProverSaturationTimeoutWeights struct {
 sourceWeights *sourceSaturationWeightsOwner
	afterPreamble    float32
	afterContract    float32
	afterUnfold      float32
	afterInhale      float32
	beforeRepetition float32
}

func NewProverSaturationTimeoutWeights(afterPreamble, afterContract, afterUnfold, afterInhale, beforeRepetition float32) *ProverSaturationTimeoutWeights {
	return &ProverSaturationTimeoutWeights{
		afterPreamble:    afterPreamble,
		afterContract:    afterContract,
		afterUnfold:      afterUnfold,
		afterInhale:      afterInhale,
		beforeRepetition: beforeRepetition,
	}
}

func (w *ProverSaturationTimeoutWeights) AfterPreamble() float32    { if w.sourceWeights!=nil&&!sourceSaturationWeightsKnown(w){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation weights unavailable"})}; return w.afterPreamble }
func (w *ProverSaturationTimeoutWeights) AfterContract() float32    { if w.sourceWeights!=nil&&!sourceSaturationWeightsKnown(w){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation weights unavailable"})}; return w.afterContract }
func (w *ProverSaturationTimeoutWeights) AfterUnfold() float32      { if w.sourceWeights!=nil&&!sourceSaturationWeightsKnown(w){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation weights unavailable"})}; return w.afterUnfold }
func (w *ProverSaturationTimeoutWeights) AfterInhale() float32      { if w.sourceWeights!=nil&&!sourceSaturationWeightsKnown(w){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation weights unavailable"})}; return w.afterInhale }
func (w *ProverSaturationTimeoutWeights) BeforeRepetition() float32 { if w.sourceWeights!=nil&&!sourceSaturationWeightsKnown(w){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation weights unavailable"})}; return w.beforeRepetition }
func (*ProverSaturationTimeoutWeights) ProductPrefix() string {
	return "ProverSaturationTimeoutWeights"
}
func (w *ProverSaturationTimeoutWeights) ProductElements() []any {
 if w.sourceWeights!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation weights product held"})}
	return []any{w.afterPreamble, w.afterContract, w.afterUnfold, w.afterInhale, w.beforeRepetition}
}

// ProverSaturationTimeoutWeightsObjT is the companion object ProverSaturationTimeoutWeights.
type ProverSaturationTimeoutWeightsObjT struct{ _ byte }

var ProverSaturationTimeoutWeightsObj = &ProverSaturationTimeoutWeightsObjT{}

// NumberOfWeights: val numberOfWeights = 5
func (*ProverSaturationTimeoutWeightsObjT) NumberOfWeights() int { return 5 }

// From: def from(weights: Seq[Float]): Option[ProverSaturationTimeoutWeights]
func (*ProverSaturationTimeoutWeightsObjT) From(weights []float32) rt.Option[*ProverSaturationTimeoutWeights] {
	if len(weights) == 5 {
		return rt.Some(NewProverSaturationTimeoutWeights(weights[0], weights[1], weights[2], weights[3], weights[4]))
	}
	return rt.None[*ProverSaturationTimeoutWeights]()
}

// ProverSaturationTimeoutsT is the object proverSaturationTimeouts nested in class Config.
type ProverSaturationTimeoutsT struct {
 sourceTimeouts *sourceConfigSaturationOwner
	config          *Config
	afterPrelude    rt.Option[*ProverStateSaturationTimeout]
	afterContract   rt.Option[*ProverStateSaturationTimeout]
	afterUnfold     rt.Option[*ProverStateSaturationTimeout]
	afterInhale     rt.Option[*ProverStateSaturationTimeout]
	beforeIteration rt.Option[*ProverStateSaturationTimeout]
}

func newProverSaturationTimeoutsT(config *Config) *ProverSaturationTimeoutsT {
	x := &ProverSaturationTimeoutsT{config: config}
	weights := config.rawCombinedSaturationTimeoutWeights()
	x.afterPrelude = x.scale(weights.AfterPreamble(), "after preamble")
	x.afterContract = x.scale(weights.AfterContract(), "after contract")
	x.afterUnfold = x.scale(weights.AfterUnfold(), "after unfold")
	x.afterInhale = x.scale(weights.AfterInhale(), "after inhale")
	x.beforeIteration = x.scale(weights.BeforeRepetition(), "before repetition")
	return x
}

// scale: private def scale(weight: Float, comment: String): Option[ProverStateSaturationTimeout]
func (x *ProverSaturationTimeoutsT) scale(weight float32, comment string) rt.Option[*ProverStateSaturationTimeout] {
 x.requireOrdinarySaturationTimeouts()
	timeout := x.config.proverSaturationTimeout.Apply()
	if weight == 0 || timeout == 0 {
		return rt.None[*ProverStateSaturationTimeout]()
	}
	scaled := math.Max(10.0, float64(weight*float32(timeout)))
	// Double.toInt saturates
	if scaled >= math.MaxInt32 {
		return rt.Some(NewProverStateSaturationTimeout(math.MaxInt32, comment))
	}
	return rt.Some(NewProverStateSaturationTimeout(int(scaled), comment))
}

func (x *ProverSaturationTimeoutsT) AfterPrelude() rt.Option[*ProverStateSaturationTimeout] {
 x.requireOrdinarySaturationTimeouts()
	return x.afterPrelude
}
func (x *ProverSaturationTimeoutsT) AfterContract() rt.Option[*ProverStateSaturationTimeout] {
 x.requireOrdinarySaturationTimeouts()
	return x.afterContract
}
func (x *ProverSaturationTimeoutsT) AfterUnfold() rt.Option[*ProverStateSaturationTimeout] {
 x.requireOrdinarySaturationTimeouts()
	return x.afterUnfold
}
func (x *ProverSaturationTimeoutsT) AfterInhale() rt.Option[*ProverStateSaturationTimeout] {
 x.requireOrdinarySaturationTimeouts()
	return x.afterInhale
}
func (x *ProverSaturationTimeoutsT) BeforeIteration() rt.Option[*ProverStateSaturationTimeout] {
 x.requireOrdinarySaturationTimeouts()
	return x.beforeIteration
}

/* object Config */

// ConfigObjT is the companion object Config. Its nested classes and objects are package-level declarations below.
type ConfigObjT struct{ _ byte }

var ConfigObj = &ConfigObjT{}

// ConfigValue is the sealed abstract class ConfigValue[T].
type ConfigValue[T any] interface {
	Is_ConfigValue()
	Value() T
	OrElse(f func(T) T) T
}

// DefaultValue is the case class DefaultValue[T](value: T) extends ConfigValue[T].
type DefaultValue[T any] struct{ value T }

func NewDefaultValue[T any](value T) *DefaultValue[T] { return &DefaultValue[T]{value: value} }

func (*DefaultValue[T]) Is_ConfigValue()        {}
func (*DefaultValue[T]) Is_DefaultValue()       {}
func (x *DefaultValue[T]) Value() T             { return x.value }
func (x *DefaultValue[T]) OrElse(f func(T) T) T { return f(x.value) }
func (*DefaultValue[T]) ProductPrefix() string  { return "DefaultValue" }
func (x *DefaultValue[T]) ProductElements() []any {
	return []any{x.value}
}

// UserValue is the case class UserValue[T](value: T) extends ConfigValue[T].
type UserValue[T any] struct{ value T }

func NewUserValue[T any](value T) *UserValue[T] { return &UserValue[T]{value: value} }

func (*UserValue[T]) Is_ConfigValue()        {}
func (*UserValue[T]) Is_UserValue()          {}
func (x *UserValue[T]) Value() T             { return x.value }
func (x *UserValue[T]) OrElse(_ func(T) T) T { return x.value }
func (*UserValue[T]) ProductPrefix() string  { return "UserValue" }
func (x *UserValue[T]) ProductElements() []any {
	return []any{x.value}
}

// Sink is the sealed trait Sink.
type Sink interface{ Is_Sink() }

// StdioT is the case object Sink.Stdio.
type StdioT struct{ _ byte }

var Stdio = &StdioT{}

func (*StdioT) Is_Sink()               {}
func (*StdioT) ProductPrefix() string  { return "Stdio" }
func (*StdioT) ProductElements() []any { return nil }

// FileT is the case object Sink.File.
type FileT struct{ _ byte }

var File = &FileT{}

func (*FileT) Is_Sink()               {}
func (*FileT) ProductPrefix() string  { return "File" }
func (*FileT) ProductElements() []any { return nil }

// SinkObjT is the object Sink.
type SinkObjT struct{ Stdio, File Sink }

var SinkObj = &SinkObjT{Stdio: Stdio, File: File}

// AssertionMode is the sealed trait AssertionMode.
type AssertionMode interface{ Is_AssertionMode() }

// PushPopT is the case object AssertionMode.PushPop.
type PushPopT struct{ _ byte }

var PushPop = &PushPopT{}

func (*PushPopT) Is_AssertionMode()      {}
func (*PushPopT) ProductPrefix() string  { return "PushPop" }
func (*PushPopT) ProductElements() []any { return nil }

// SoftConstraintsT is the case object AssertionMode.SoftConstraints.
type SoftConstraintsT struct{ _ byte }

var SoftConstraints = &SoftConstraintsT{}

func (*SoftConstraintsT) Is_AssertionMode()      {}
func (*SoftConstraintsT) ProductPrefix() string  { return "SoftConstraints" }
func (*SoftConstraintsT) ProductElements() []any { return nil }

// AssertionModeObjT is the object AssertionMode.
type AssertionModeObjT struct{ PushPop, SoftConstraints AssertionMode }

var AssertionModeObj = &AssertionModeObjT{PushPop: PushPop, SoftConstraints: SoftConstraints}

// ExhaleMode is the sealed trait ExhaleMode.
type ExhaleMode interface{ Is_ExhaleMode() }

// GreedyT is the case object ExhaleMode.Greedy.
type GreedyT struct{ _ byte }

var Greedy = &GreedyT{}

func (*GreedyT) Is_ExhaleMode()         {}
func (*GreedyT) ProductPrefix() string  { return "Greedy" }
func (*GreedyT) ProductElements() []any { return nil }

// MoreCompleteT is the case object ExhaleMode.MoreComplete.
type MoreCompleteT struct{ _ byte }

var MoreComplete = &MoreCompleteT{}

func (*MoreCompleteT) Is_ExhaleMode()         {}
func (*MoreCompleteT) ProductPrefix() string  { return "MoreComplete" }
func (*MoreCompleteT) ProductElements() []any { return nil }

// MoreCompleteOnDemandT is the case object ExhaleMode.MoreCompleteOnDemand.
type MoreCompleteOnDemandT struct{ _ byte }

var MoreCompleteOnDemand = &MoreCompleteOnDemandT{}

func (*MoreCompleteOnDemandT) Is_ExhaleMode()         {}
func (*MoreCompleteOnDemandT) ProductPrefix() string  { return "MoreCompleteOnDemand" }
func (*MoreCompleteOnDemandT) ProductElements() []any { return nil }

// ExhaleModeObjT is the object ExhaleMode.
type ExhaleModeObjT struct{ Greedy, MoreComplete, MoreCompleteOnDemand ExhaleMode }

var ExhaleModeObj = &ExhaleModeObjT{Greedy: Greedy, MoreComplete: MoreComplete, MoreCompleteOnDemand: MoreCompleteOnDemand}

// JoinModeT is the object JoinMode extends Enumeration.
type JoinModeT struct {
	rt.Enumeration
	off, impure, all *rt.EnumValue
}

var JoinMode = newJoinModeT()

func newJoinModeT() *JoinModeT {
	e := &JoinModeT{}
	e.off = e.NewValue("Off")
	e.impure = e.NewValue("Impure")
	e.all = e.NewValue("All")
	return e
}

func (e *JoinModeT) Off() *rt.EnumValue    { return e.off }
func (e *JoinModeT) Impure() *rt.EnumValue { return e.impure }
func (e *JoinModeT) All() *rt.EnumValue    { return e.all }

// HelpText: private[Config] final def helpText: String
func (e *JoinModeT) HelpText() string {
	return fmt.Sprintf("  %d (off): No additional joins\n", e.off.Id()) +
		fmt.Sprintf("  %d (impure): Immediately join all branch on impure conditionals\n", e.impure.Id()) +
		fmt.Sprintf("  %d (all): Join all branches when possible\n", e.all.Id())
}

// ProverStateSaturationTimeout is the case class ProverStateSaturationTimeout(timeout: Int, comment: String).
type ProverStateSaturationTimeout struct {
 sourceTimeout *sourceStateSaturationTimeoutOwner
	timeout int
	comment string
}

func NewProverStateSaturationTimeout(timeout int, comment string) *ProverStateSaturationTimeout {
	return &ProverStateSaturationTimeout{timeout: timeout, comment: comment}
}

func (x *ProverStateSaturationTimeout) Timeout() int        { if x.sourceTimeout!=nil&&!sourceStateSaturationTimeoutKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation timeout unavailable"})}; return x.timeout }
func (x *ProverStateSaturationTimeout) Comment() string     { if x.sourceTimeout!=nil&&!sourceStateSaturationTimeoutKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation timeout unavailable"})}; return x.comment }
func (*ProverStateSaturationTimeout) ProductPrefix() string { return "ProverStateSaturationTimeout" }
func (x *ProverStateSaturationTimeout) ProductElements() []any {
 if x.sourceTimeout!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source saturation timeout product held"})}
	return []any{x.timeout, x.comment}
}

// StateConsolidationModeT is the object StateConsolidationMode extends Enumeration.
type StateConsolidationModeT struct {
	rt.Enumeration
	minimal, default_, retrying, minimalRetrying, moreCompleteExhale, lastRetry, retryingFailOnly, lastRetryFailOnly *rt.EnumValue
}

var StateConsolidationMode = newStateConsolidationModeT()

func newStateConsolidationModeT() *StateConsolidationModeT {
	e := &StateConsolidationModeT{}
	e.minimal = e.NewValue("Minimal")
	e.default_ = e.NewValue("Default")
	e.retrying = e.NewValue("Retrying")
	e.minimalRetrying = e.NewValue("MinimalRetrying")
	e.moreCompleteExhale = e.NewValue("MoreCompleteExhale")
	e.lastRetry = e.NewValue("LastRetry")
	e.retryingFailOnly = e.NewValue("RetryingFailOnly")
	e.lastRetryFailOnly = e.NewValue("LastRetryFailOnly")
	return e
}

func (e *StateConsolidationModeT) Minimal() *rt.EnumValue            { return e.minimal }
func (e *StateConsolidationModeT) Default() *rt.EnumValue            { return e.default_ }
func (e *StateConsolidationModeT) Retrying() *rt.EnumValue           { return e.retrying }
func (e *StateConsolidationModeT) MinimalRetrying() *rt.EnumValue    { return e.minimalRetrying }
func (e *StateConsolidationModeT) MoreCompleteExhale() *rt.EnumValue { return e.moreCompleteExhale }
func (e *StateConsolidationModeT) LastRetry() *rt.EnumValue          { return e.lastRetry }
func (e *StateConsolidationModeT) RetryingFailOnly() *rt.EnumValue   { return e.retryingFailOnly }
func (e *StateConsolidationModeT) LastRetryFailOnly() *rt.EnumValue  { return e.lastRetryFailOnly }

// HelpText: private[Config] final def helpText: String
func (e *StateConsolidationModeT) HelpText() string {
	return fmt.Sprintf("  %d (minimal): Minimal work, many incompletenesses\n", e.minimal.Id()) +
		fmt.Sprintf("  %d (default): Most work, fewest incompletenesses\n", e.default_.Id()) +
		fmt.Sprintf("  %d (retrying): Similar to %d, but less eager (optional and failure-driven consolidation only on retry)\n", e.retrying.Id(), e.default_.Id()) +
		fmt.Sprintf("  %d (minimalRetrying): Less eager and less complete than %d\n", e.minimalRetrying.Id(), e.default_.Id()) +
		fmt.Sprintf("  %d (moreCompleteExhale): Intended for use with --moreCompleteExhale / --exhaleMode=1\n", e.moreCompleteExhale.Id()) +
		fmt.Sprintf("  %d (lastRetry): Similar to %d, but only on last retry\n", e.lastRetry.Id(), e.retrying.Id()) +
		fmt.Sprintf("  %d (retryingFailOnly): Similar to %d, but performs no optional consolidation at all.\n", e.retryingFailOnly.Id(), e.retrying.Id()) +
		fmt.Sprintf("  %d (lastRetryFailOnly): Similar to %d, but performs no optional consolidation at all.\n", e.lastRetryFailOnly.Id(), e.lastRetry.Id())
}

/* Command-line parsing: the behaviour of org.rogach.scallop 4.0.4 that Config relies on */

// configArgType is org.rogach.scallop.ArgType.
type configArgType int

const (
	// configArgFlag: Option takes no argument. At all. It is either there or it isn't.
	configArgFlag configArgType = iota
	// configArgSingle: Option takes only one argument. (for example, .opt[Int])
	configArgSingle
	// configArgList: Option takes any number of arguments. (.opt[List[Int]])
	configArgList
)

// configCall is one invocation of an option: the name it was invoked by and its arguments.
type configCall = rt.Tuple2[string, []string]

// configValueConverter is org.rogach.scallop.ValueConverter[A].
type configValueConverter[A any] struct {
	parse   func(s []configCall) rt.Either[string, rt.Option[A]]
	argType configArgType
}

// configFlagConverter is scallop's flagConverter.
func configFlagConverter() configValueConverter[bool] {
	return configValueConverter[bool]{
		argType: configArgFlag,
		parse: func(s []configCall) rt.Either[string, rt.Option[bool]] {
			switch {
			case len(s) == 1 && len(s[0].F2) == 0:
				return rt.Right[string, rt.Option[bool]](rt.Some(true))
			case len(s) == 0:
				return rt.Right[string, rt.Option[bool]](rt.None[bool]())
			default:
				return rt.Left[string, rt.Option[bool]]("too many arguments for flag option")
			}
		},
	}
}

// configSingleArgConverter is scallop's singleArgConverter(conv, handler). A nil handler is the empty one.
func configSingleArgConverter[A any](conv func(string) A, handler func(error) (string, bool)) configValueConverter[A] {
	return configValueConverter[A]{
		argType: configArgSingle,
		parse: func(s []configCall) rt.Either[string, rt.Option[A]] {
			switch {
			case len(s) == 1 && len(s[0].F2) == 1:
				return rt.TryCatch(func() rt.Either[string, rt.Option[A]] {
					return rt.Right[string, rt.Option[A]](rt.Some(conv(s[0].F2[0])))
				}, func(e error) (rt.Either[string, rt.Option[A]], bool) {
					if handler != nil {
						if msg, ok := handler(e); ok {
							return rt.Left[string, rt.Option[A]](msg), true
						}
					}
					return rt.Left[string, rt.Option[A]](e.Error()), true
				}, nil)
			case len(s) == 0:
				return rt.Right[string, rt.Option[A]](rt.None[A]())
			default:
				return rt.Left[string, rt.Option[A]]("you should provide exactly one argument for this option")
			}
		},
	}
}

// configStringConverter is scallop's stringConverter.
func configStringConverter() configValueConverter[string] {
	return configSingleArgConverter(func(s string) string { return s }, nil)
}

// configIntConverter is scallop's intConverter.
func configIntConverter() configValueConverter[int] {
	return configSingleArgConverter(configToInt, func(e error) (string, bool) {
		_, ok := e.(*configNumberFormatException)
		return "bad Int value", ok
	})
}

// configStringPropsConverter is scallop's stringPropsConverter.
func configStringPropsConverter() configValueConverter[rt.Map[string, string]] {
	return configValueConverter[rt.Map[string, string]]{
		argType: configArgList,
		parse: func(s []configCall) rt.Either[string, rt.Option[rt.Map[string, string]]] {
			var m rt.Map[string, string]
			for _, call := range s {
				for _, arg := range call.F2 {
					arg = configJavaTrim(arg)
					if arg == "," {
						continue
					}
					for _, pair := range configSplitUnescaped(arg, ',') {
						kv := configSplitUnescaped(strings.ReplaceAll(pair, "\\,", ","), '=')
						if len(kv) < 2 {
							return rt.Left[string, rt.Option[rt.Map[string, string]]](fmt.Sprintf(
								"java.lang.ArrayIndexOutOfBoundsException: Index %d out of bounds for length %d", len(kv), len(kv)))
						}
						m = m.Updated(strings.ReplaceAll(kv[0], "\\=", "="), strings.ReplaceAll(kv[1], "\\=", "="))
					}
				}
			}
			if m.NonEmpty() {
				return rt.Right[string, rt.Option[rt.Map[string, string]]](rt.Some(m))
			}
			return rt.Right[string, rt.Option[rt.Map[string, string]]](rt.None[rt.Map[string, string]]())
		},
	}
}

// configCliOption is org.rogach.scallop.CliOption, with the value type hidden in the functions.
type configCliOption struct {
	name string
	// longName and short are "" if the option has none.
	longName   string
	short      string
	descr      string
	argLine    string
	argType    configArgType
	positional bool
	required   bool
	hidden     bool
	// parse runs the converter: Left(message), or Right(whether a value was found).
	parse func(s []configCall) rt.Either[string, bool]
	// assign stores the converted value, or else the default, in the field of the Config.
	assign func(s []configCall)
	// fail makes every later access to the option throw e.
	fail func(e error)
}

func newConfigCliOption[A any](target *silver.ScallopOption[A], dflt rt.Option[A], conv configValueConverter[A]) *configCliOption {
	set := func(v rt.Option[A]) {
		x, ok := v.Unpack()
		*target = silver.NewScallopOption(x, ok)
	}
	set(dflt)
	return &configCliOption{
		argType: conv.argType,
		parse: func(s []configCall) rt.Either[string, bool] {
			r := conv.parse(s)
			if r.IsLeft() {
				return rt.Left[string, bool](r.LeftGet())
			}
			return rt.Right[string, bool](r.RightGet().IsDefined())
		},
		assign: func(s []configCall) {
			r := conv.parse(s)
			if r.IsLeft() {
				set(rt.None[A]())
				return
			}
			set(r.RightGet().OrElse(func() rt.Option[A] { return dflt }))
		},
		fail: func(e error) { *target = silver.NewFailedScallopOption[A]("", e) },
	}
}

// configOpt is ScallopConf.opt[A](name, descr = .., default = .., noshort = true)(conv).
func configOpt[A any](p *configParser, target *silver.ScallopOption[A], name string, descr string, dflt rt.Option[A], conv configValueConverter[A]) *configCliOption {
	o := newConfigCliOption(target, dflt, conv)
	o.name, o.longName, o.descr = name, name, descr
	o.argLine = "--" + name
	switch conv.argType {
	case configArgSingle:
		o.argLine += "  <arg>"
	case configArgList:
		o.argLine += "  <arg>..."
	}
	p.opts = append(p.opts, o)
	return o
}

// configProps is ScallopConf.props[String](name, descr, keyName, valueName).
func configProps(p *configParser, target *rt.Map[string, string], name string, descr string, keyName string, valueName string) {
	var value silver.ScallopOption[rt.Map[string, string]]
	o := newConfigCliOption(&value, rt.Some(rt.EmptyMap[string, string]()), configStringPropsConverter())
	o.name, o.short, o.descr = name, name, descr
	o.argLine = fmt.Sprintf("-%s%s=%s [%s=%s]...", name, keyName, valueName, keyName, valueName)
	assign := o.assign
	o.assign = func(s []configCall) {
		assign(s)
		*target = value.GetOrElse(rt.EmptyMap[string, string])
	}
	p.opts = append(p.opts, o)
}

// configParsed is an option invocation found on the command line.
type configParsed struct {
	option     *configCliOption
	invocation string
	args       []string
}

// configParser is org.rogach.scallop.Scallop: the option definitions and the arguments to parse.
type configParser struct {
	args    []string
	opts    []*configCliOption
	helpOpt *configCliOption
	parsed  []configParsed
	// failure is the exception that ended the parsing, if any.
	failure error
	// parent are the options (including the trailing argument) defined by SilFrontendConfig.
	parent map[*configCliOption]bool
}

func newConfigParser(args []string) *configParser {
	return &configParser{
		args: args,
		helpOpt: &configCliOption{
			name:     "help",
			longName: "help",
			short:    "h",
			descr:    "Show help message",
			argLine:  "-h, --help",
			argType:  configArgFlag,
		},
		parent: map[*configCliOption]bool{},
	}
}

// defineParentOptions defines the options of SilFrontendConfig, in source order. They are needed here to
// split the command line correctly and to print the help text; the values are stored by the parent.
func (p *configParser) defineParentOptions() {
	flag := func(name string, descr string, hidden bool) {
		o := configOpt(p, new(silver.ScallopOption[bool]), name, descr, rt.Some(false), configFlagConverter())
		o.hidden = hidden
		p.parent[o] = true
	}
	single := func(name string, descr string, hidden bool, conv configValueConverter[string]) {
		o := configOpt(p, new(silver.ScallopOption[string]), name, descr, rt.None[string](), conv)
		o.hidden = hidden
		p.parent[o] = true
	}

	flag("parseOnly", "Exit right after parsing the program", true)

	file := newConfigCliOption(new(silver.ScallopOption[string]), rt.None[string](), configStringConverter())
	file.name, file.descr, file.argLine = "file", "The file to verify.", "file (required)"
	file.positional, file.required = true, true
	p.opts = append(p.opts, file)
	p.parent[file] = true

	flag("dependencies", "Print full information about dependencies.", true)
	flag("no-timing", "Don't display timing information", true)
	single("select", "Selects specific Viper methods, functions and predicates to be be verified along with the necessary "+
		"dependencies. All other parts of the given Viper program will be ignored. "+
		"The expected format is a list of method/function/predicate names separated by commas, e.g., name1,name2,name3.",
		true, configStringConverter())
	flag("ignoreFile", "Ignore the file (in particular, don't check that it can actually be read).", true)
	flag("disableCaching", "Used for ViperServer. Cache verification errors to speed up the"+
		"verification process", true)
	flag("ideModeAdvanced", "Used for symbolic execution debugging in ViperIDE. Produce the symbolic execution "+
		"log report.", true)
	flag("enableSmokeDetection", "Enable smoke detection (if enabled, refute false statements are inserted in the code in order to detect unsound specifications).", false)
	flag("disableDefaultPlugins", "Deactivate all default plugins.", true)
	single("plugin", "Load plugin(s) with given class name(s). Several plugins can be separated by ':'. "+
		"The fully qualified class name of the plugin should be specified.",
		false, configStringConverter())
	single("counterexample", "Return counterexample for errors. Pass 'resolved' for the human-readable backend-independent "+
		"counterexample (heap resources bound to their AST nodes), or 'raw' for the backend-independent "+
		"counterexample with heap resources keyed by backend-internal identifiers. The following are legacy "+
		"formats: 'native' for returning the native model from the backend, 'variables' for returning a model "+
		"of all local Viper variables, and 'mapped' (only available on Silicon) for returning a model with Ref "+
		"variables resolved to object-like structures.",
		false, configSingleArgConverter(func(s string) string {
			switch s {
			case "native", "variables", "mapped", "resolved", "raw":
				return s
			}
			panic(rt.NewIllegalArgumentException("Unsupported counterexample model provided. Expected 'resolved', 'raw', 'native', 'variables' or 'mapped' but got " + s))
		}, nil))
	flag("disableTerminationPlugin", "Disable the termination plugin, which adds termination checks to functions, "+
		"methods and loops.", true)
	flag("disableAdtPlugin", "Disable the ADT plugin, which adds support for ADTs as a built-in type.", true)
	flag("assumeInjectivityOnInhale", "Assumes injectivity of the receiver expression when inhaling quantified permissions, instead of checking it.", false)
	flag("respectFunctionPrePermAmounts", "Respects precise permission amounts in function preconditions instead of only checking read access.", false)
	flag("submitForEvaluation", "Whether to allow storing the current program for future evaluation.", false)
	flag("reportPartialResults", "Whether to report partial verification success and failure for individual members and branches via the StdIOReporter.", false)
}

// isHelpRequested: help is only shown if it is requested by the very first argument.
func (p *configParser) isHelpRequested() bool {
	return len(p.args) > 0 && (p.args[0] == "--help" || p.args[0] == "-h")
}

// parseAll parses the arguments and assigns all option values. It returns the scallop exception, if any.
func (p *configParser) parseAll() error {
	return rt.TryCatch(func() error {
		p.parsed = p.parse(configLoadArgList(p.args))
		for _, o := range p.opts {
			o.assign(p.callsOf(o))
		}
		return nil
	}, func(e error) (error, bool) {
		return e, true
	}, nil)
}

// failOptions makes every later access to an option throw e, the exception that ended the parsing.
func (p *configParser) failOptions(e error) {
	p.failure = e
	for _, o := range p.opts {
		o.fail(e)
	}
}

// configLoadArgList is ScallopArgListLoader.loadArgList: if the first argument is "@file" or "@--", all
// arguments are read from that file or from stdin instead.
func configLoadArgList(args []string) []string {
	if len(args) == 0 || !strings.HasPrefix(args[0], "@") {
		return args
	}
	filename := "<stdin>"
	inputStream := os.Stdin
	if args[0] != "@--" {
		// read options from a file (canned config)
		filename = args[0][1:]
		f, err := os.Open(filename)
		if err != nil {
			panic(rt.NewFileNotFoundException(filename, err))
		}
		inputStream = f
	}
	defer inputStream.Close()
	content, err := io.ReadAll(inputStream)
	if err != nil {
		// Java already fails to open a directory
		panic(rt.NewFileNotFoundException(filename, err))
	}
	tokens, expected := configTokenize([]rune(string(content)))
	if expected != "" {
		panic(newConfigScallopException("OptionReaderFailure",
			fmt.Sprintf("Unexpected end of file when reading options from %s, expected %s", filename, expected)))
	}
	return tokens
}

// configTokenize is ArgumentTokenizer.tokenize. It splits the input into individual arg tokens, accounting for
// quotes and whitespace escaping. If the input ends too early, expected tells what is missing. The results
// Failed and "remaining input" of the Scala parser cannot occur: every non-empty rest starts a token.
//
// Tokenisation mechanism should be as similar to shell as possible - content in single quotes
// is passed through as-is, content in double quotes allows escaping of `"` and `\` characters
// via `\` character, and `\` outside quotes can be used to escape any character whatsoever.
func configTokenize(input []rune) (tokens []string, expected string) {
	i, l := 0, len(input)
	for {
		for i < l && configIsWhitespace(input[i]) {
			i++
		}
		if i == l {
			return tokens, ""
		}
		var b strings.Builder
		for i < l && !configIsWhitespace(input[i]) {
			switch input[i] {
			case '\'':
				i++
				for i < l && input[i] != '\'' {
					b.WriteRune(input[i])
					i++
				}
				if i == l {
					return nil, "'"
				}
				i++
			case '"':
				i++
				for i < l && input[i] != '"' {
					if input[i] == '\\' {
						if i+1 == l {
							return nil, "escaped char"
						}
						if input[i+1] != '\\' && input[i+1] != '"' {
							b.WriteRune('\\')
						}
						i++
					}
					b.WriteRune(input[i])
					i++
				}
				if i == l {
					return nil, "\""
				}
				i++
			case '\\':
				if i+1 == l {
					return nil, "escaped char"
				}
				b.WriteRune(input[i+1])
				i += 2
			default:
				b.WriteRune(input[i])
				i++
			}
		}
		tokens = append(tokens, b.String())
	}
}

// configIsWhitespace is java.lang.Character.isWhitespace.
func configIsWhitespace(r rune) bool {
	switch {
	case r >= '\t' && r <= '\r', r >= 0x1C && r <= 0x1F:
		return true
	case r == 0x00A0, r == 0x2007, r == 0x202F:
		return false
	}
	return unicode.In(r, unicode.Z)
}

// callsOf returns the invocations of an option.
func (p *configParser) callsOf(o *configCliOption) []configCall {
	var calls []configCall
	for _, x := range p.parsed {
		if x.option == o {
			calls = append(calls, configCall{F1: x.invocation, F2: x.args})
		}
	}
	return calls
}

// isSupplied tests if this option was explicitly provided by argument list (not from default).
func (p *configParser) isSupplied(name string) bool {
	if p.failure != nil {
		panic(p.failure)
	}
	for _, o := range p.opts {
		if o.name == name {
			r := o.parse(p.callsOf(o))
			return !r.IsLeft() && r.RightGet()
		}
	}
	panic(newConfigScallopException("UnknownOption", fmt.Sprintf("Unknown option '%s'", name)))
}

// parentArgs renders the invocations of the parent's options in the form that silver.SilFrontendConfigBase
// parses. The file comes last, after the separator "--", so that a name that starts with "-" is not taken for an
// option. Options with malformed arguments are left out; verify reports them.
func (p *configParser) parentArgs() []string {
	var out, file []string
	for _, o := range p.opts {
		calls := p.callsOf(o)
		if r := o.parseOrNone(calls, p.parent[o]); !r {
			continue
		}
		switch {
		case o.positional:
			file = append(file, calls[0].F2[0])
		case o.argType == configArgFlag:
			out = append(out, "--"+o.longName)
		default:
			out = append(out, "--"+o.longName+"="+calls[0].F2[0])
		}
	}
	if len(file) > 0 {
		out = append(append(out, "--"), file...)
	}
	return out
}

// parseOrNone tells whether a parent option has a well-formed value on the command line.
func (o *configCliOption) parseOrNone(calls []configCall, isParent bool) bool {
	if !isParent {
		return false
	}
	r := o.parse(calls)
	return !r.IsLeft() && r.RightGet()
}

// verify makes sure that all present arguments are in proper format and all required ones are present.
func (p *configParser) verify() {
	for _, o := range p.opts {
		calls := p.callsOf(o)
		res := o.parse(calls)
		if res.IsLeft() {
			var args []string
			for _, call := range calls {
				args = append(args, strings.Join(call.F2, " "))
			}
			panic(newConfigWrongOptionFormat(o.name, strings.Join(args, " "), res.LeftGet()))
		}
		// file is the only required option and has no default
		if o.required && !res.RightGet() {
			panic(newConfigRequiredOptionNotFound(o.name))
		}
	}
}

// configIsOptionName tests whether this string contains option name, not some number.
func configIsOptionName(s string) bool {
	r := []rune(s)
	// Char.isDigit sees one UTF-16 unit, so digits outside of the BMP do not count.
	return len(r) > 1 && r[0] == '-' && !(r[1] <= 0xFFFF && unicode.IsDigit(r[1]))
}

// optionWithShortName finds an option, that responds to this short name.
func (p *configParser) optionWithShortName(short string) *configCliOption {
	for _, o := range p.opts {
		if o.short == short {
			return o
		}
	}
	if p.helpOpt.short == short {
		return p.helpOpt
	}
	panic(newConfigUnknownOption(short))
}

// optionWithLongName finds an option, that responds to this long name.
func (p *configParser) optionWithLongName(name string) *configCliOption {
	for _, o := range p.opts {
		if o.longName != "" && o.longName == name {
			return o
		}
	}
	if p.helpOpt.longName == name {
		return p.helpOpt
	}
	panic(newConfigUnknownOption(name))
}

// parse is Scallop.parse. There are no number-only options, so arguments like -5 are trailing ones.
func (p *configParser) parse(args []string) []configParsed {
	var acc []configParsed
	var leadingArgs []string

next:
	for len(args) > 0 {
		head, tail := args[0], args[1:]
		if head == "--" {
			// separator overrides any options that may follow, all remaining arguments go into trailing arguments
			return append(acc, p.parseRest(leadingArgs, nil, tail)...)
		}
		if !configIsOptionName(head) {
			// head is not an option, so it is a "leading trailing argument":
			// trailing argument that may be followed by some options
			leadingArgs = append(leadingArgs, head)
			args = tail
			continue
		}

		var option *configCliOption
		var invocation string
		if strings.HasPrefix(head, "--") {
			// parse --arg=value option style
			for _, o := range p.opts {
				if o.longName != "" && strings.HasPrefix(head, "--"+o.longName+"=") {
					acc = append(acc, configParsed{option: o, invocation: o.longName, args: []string{head[len("--"+o.longName+"="):]}})
					args = tail
					continue next
				}
			}
			// parse --arg value... option style
			invocation = head[2:]
			option = p.optionWithLongName(invocation)
		} else {
			chars := []rune(head)
			option = p.optionWithShortName(string(chars[1]))
			if len(chars) > 2 {
				rest := string(chars[2:])
				if option.argType == configArgFlag {
					rest = "-" + rest
				}
				args = rt.Concat([]string{string(chars[:2]), rest}, tail)
				continue
			}
			invocation = head[1:]
		}

		matched := 0
		switch option.argType {
		case configArgSingle:
			matched = min(1, len(tail))
		case configArgList:
			for matched < len(tail) && !configIsOptionName(tail[matched]) {
				matched++
			}
		}
		if matched == len(tail) {
			// proceed to trailing args parsing
			return append(acc, p.parseRest(leadingArgs, &configParsed{option: option, invocation: invocation}, tail)...)
		}
		acc = append(acc, configParsed{option: option, invocation: invocation, args: tail[:matched:matched]})
		args = tail[matched:]
	}

	if len(leadingArgs) == 0 {
		return acc
	}
	// only trailing args left - proceed to trailing args parsing
	return append(acc, p.parseRest(nil, nil, leadingArgs)...)
}

// parseRest is goParseRest of Scallop.parse: it parses the last option together with the trailing arguments.
func (p *configParser) parseRest(leadingArgs []string, last *configParsed, trailingArgs []string) []configParsed {
	if last != nil {
		switch last.option.argType {
		// handle simple option types immediately to avoid going into trailing args parsing with extra options
		case configArgFlag:
			return rt.Concat([]configParsed{{option: last.option, invocation: last.invocation}}, p.parseRest(leadingArgs, nil, trailingArgs))
		case configArgSingle:
			if len(trailingArgs) == 0 {
				panic(newConfigWrongOptionFormat(last.option.name, "", "you should provide exactly one argument"))
			}
			return rt.Concat([]configParsed{{option: last.option, invocation: last.invocation, args: trailingArgs[:1:1]}},
				p.parseRest(leadingArgs, nil, trailingArgs[1:]))
		default:
			// short-circuit parsing when there are no trailing args - to get better error messages
			if len(trailingArgs) == 0 {
				return []configParsed{{option: last.option, invocation: last.invocation}}
			}
		}
	}

	// The special cases of Scallop for a single trailing option of type LIST, and for no trailing option at
	// all, cannot occur: `file` is always defined and has type SINGLE.
	var trailingOptions []*configCliOption
	for _, o := range p.opts {
		if o.positional {
			trailingOptions = append(trailingOptions, o)
		}
	}

	result := configParseTrailing(leadingArgs, last, trailingArgs, trailingOptions, configTrailingResult{})
	if len(result.excessArguments) > 0 {
		panic(newConfigScallopException("ExcessArguments",
			fmt.Sprintf("Excess arguments provided: '%s'", strings.Join(result.excessArguments, " "))))
	}
	for _, m := range result.result {
		if m.failed {
			if m.option.required && m.message == "not enough arguments" {
				panic(newConfigRequiredOptionNotFound(m.option.name))
			}
			panic(newConfigWrongOptionFormat(m.option.name, strings.Join(m.args, " "), m.message))
		}
	}
	var out []configParsed
	for _, m := range result.result {
		if len(m.args) > 0 || m.option.required {
			out = append(out, configParsed{option: m.option, invocation: m.invocation, args: m.args})
		}
	}
	return out
}

// configTrailingMatch is an element of TrailingArgumentsParser.ParseResult.result: the arguments matched by
// an option and, if failed, the converter's error message.
type configTrailingMatch struct {
	option     *configCliOption
	invocation string
	failed     bool
	message    string
	args       []string
}

// configTrailingResult is TrailingArgumentsParser.ParseResult. It contains error messages or matched argument
// lists for each option, also storing number of arguments that failed to match and excess arguments.
//
// Also defines ordering for selecting best-match failure from list of failures.
type configTrailingResult struct {
	// result has the latest match first while parsing is in progress.
	result               []configTrailingMatch
	failedArgumentsCount int
	excessArguments      []string
}

func (r configTrailingResult) failedConverters() int {
	n := 0
	for _, m := range r.result {
		if m.failed {
			n++
		}
	}
	return n
}

func (r configTrailingResult) compare(other configTrailingResult) int {
	if a, b := r.failedConverters(), other.failedConverters(); a != b {
		return a - b
	}
	return r.failedArgumentsCount - other.failedArgumentsCount
}

func (r configTrailingResult) isFailed() bool {
	return r.failedArgumentsCount > 0 || len(r.excessArguments) > 0 || r.failedConverters() > 0
}

// finished returns r with the matches in command-line order and the given arguments left unmatched.
func (r configTrailingResult) finished(failedArgumentsCount int, excessArguments []string) configTrailingResult {
	return configTrailingResult{
		result:               rt.Reverse(r.result),
		failedArgumentsCount: r.failedArgumentsCount + failedArgumentsCount,
		excessArguments:      excessArguments,
	}
}

// configMatchTrailing is the local method `inner` of TrailingArgumentsParser.parse. recur receives
// (parseResultSoFar, matchedArgs, remainingArgs).
func configMatchTrailing(args []string, option *configCliOption, invocation string, resultAcc configTrailingResult,
	recur func(configTrailingResult, []string, []string) configTrailingResult) configTrailingResult {
	minLength := 0
	if option.argType != configArgFlag && option.required {
		minLength = 1
	}
	maxLength := 0
	switch option.argType {
	case configArgSingle:
		maxLength = min(1, len(args))
	case configArgList:
		maxLength = len(args)
	}

	if minLength > maxLength {
		return recur(configTrailingResult{
			result: rt.Concat([]configTrailingMatch{{option: option, invocation: invocation, failed: true, message: "not enough arguments", args: args}},
				resultAcc.result),
			failedArgumentsCount: resultAcc.failedArgumentsCount + len(args),
		}, nil, nil)
	}

	// start with maximum allowed length for this argument type,
	// try matching, if failed, reduce length by 1 and repeat
	// store best match so far, return it in case of error
	var bestMatch configTrailingResult
	hasBestMatch := false
	for matchLength := maxLength; matchLength >= minLength; matchLength-- {
		matchedArgs, restArgs := args[:matchLength:matchLength], args[matchLength:]

		match := configTrailingMatch{option: option, invocation: invocation, args: matchedArgs}
		failedArgumentsCount := resultAcc.failedArgumentsCount
		if option.required || matchLength > 0 {
			if r := option.parse([]configCall{{F1: invocation, F2: matchedArgs}}); r.IsLeft() {
				match.failed, match.message = true, r.LeftGet()
				failedArgumentsCount += len(matchedArgs)
			}
		}
		result := recur(configTrailingResult{
			result:               rt.Concat([]configTrailingMatch{match}, resultAcc.result),
			failedArgumentsCount: failedArgumentsCount,
			excessArguments:      resultAcc.excessArguments,
		}, matchedArgs, restArgs)

		if !result.isFailed() {
			return result
		}
		if !hasBestMatch || bestMatch.compare(result) > 0 {
			bestMatch, hasBestMatch = result, true
		}
	}
	return bestMatch
}

// configParseTrailing is TrailingArgumentsParser.parse. It parses the trailing arguments (including the
// arguments to last option), using a simple backtracking algorithm.
//
// leadingArgs are the trailing arguments before the last multi-arg option (empty if there was none), last is
// that option (nil if there was none), and trailingArgs are the arguments after it, including its own.
func configParseTrailing(leadingArgs []string, last *configParsed, trailingArgs []string, trailingOptions []*configCliOption,
	resultAcc configTrailingResult) configTrailingResult {
	if len(leadingArgs) > 0 {
		if len(trailingOptions) == 0 {
			// some leading arguments are still left, but there are no trailing arguments to match them
			return resultAcc.finished(len(leadingArgs)+len(trailingArgs), leadingArgs)
		}
		if last == nil {
			return configParseTrailing(nil, nil, rt.Concat(leadingArgs, trailingArgs), trailingOptions, resultAcc)
		}
		return configMatchTrailing(leadingArgs, trailingOptions[0], "", resultAcc,
			func(trailingOptionResultAcc configTrailingResult, trailingOptionMatchedArgs []string, trailingOptionRestArgs []string) configTrailingResult {
				if len(trailingOptionRestArgs) > 0 {
					return configParseTrailing(trailingOptionRestArgs, last, trailingArgs, trailingOptions[1:], trailingOptionResultAcc)
				}
				// The worst case.
				// We now have to parse the last multi-arg option. But it can be preceded and followed by arguments
				// for the same trailing arg option - for example in "t1 t2 --opt a1 a2 t3 t4",
				// we need to correctly attribute t1,t2,t3,t4 to single trailing option.
				// So here we need to parse multi-arg option, then take arguments for the previously parsed
				// trailing option, prepend them to the rest of the arguments and re-parse the trailing option.
				return configMatchTrailing(trailingArgs, last.option, last.invocation, trailingOptionResultAcc,
					func(multiArgOptionResultAcc configTrailingResult, _ []string, multiArgOptionRestArgs []string) configTrailingResult {
						// The first two results are those of the multi-arg option and of the trailing option.
						matches := multiArgOptionResultAcc.result
						return configParseTrailing(nil, nil, rt.Concat(trailingOptionMatchedArgs, multiArgOptionRestArgs), trailingOptions,
							configTrailingResult{
								result:               rt.Concat(matches[:1:1], matches[2:]),
								failedArgumentsCount: multiArgOptionResultAcc.failedArgumentsCount,
								excessArguments:      multiArgOptionResultAcc.excessArguments,
							})
					})
			})
	}

	switch {
	case last != nil:
		return configMatchTrailing(trailingArgs, last.option, last.invocation, resultAcc,
			func(result configTrailingResult, _ []string, restArgs []string) configTrailingResult {
				// This multi-arg option was not preceded by any trailing arguments,
				// so here we can just recurse into further parsing
				return configParseTrailing(nil, nil, restArgs, trailingOptions, result)
			})
	case len(trailingOptions) == 0:
		if len(trailingArgs) == 0 {
			return resultAcc.finished(0, resultAcc.excessArguments)
		}
		// some arguments are still left, and there are no converters to match them
		return resultAcc.finished(len(trailingArgs), trailingArgs)
	default:
		return configMatchTrailing(trailingArgs, trailingOptions[0], "", resultAcc,
			func(result configTrailingResult, _ []string, restArgs []string) configTrailingResult {
				return configParseTrailing(nil, nil, restArgs, trailingOptions[1:], result)
			})
	}
}

// printHelp is ScallopConf.printHelp(): banner, options and trailing arguments, wrapped to the given width.
func (p *configParser) printHelp(banner string, width int) {
	// The parent's Banner() still contains the margin characters of the Scala string literal.
	fmt.Println(banner)

	var options, trailing []*configCliOption
	for _, o := range p.opts {
		if o.positional {
			trailing = append(trailing, o)
		} else if !o.hidden {
			options = append(options, o)
		}
	}
	sort.SliceStable(options, func(i, j int) bool {
		return strings.ToLower(options[i].name) < strings.ToLower(options[j].name)
	})
	options = append(options, p.helpOpt)

	help := configFormatHelp(options, width) + "\n\n trailing arguments:\n" + configFormatHelp(trailing, width)

	// remove trailing whitespace
	lines := strings.Split(help, "\n")
	for i, l := range lines {
		lines[i] = strings.TrimRightFunc(l, configIsWhitespace)
	}
	fmt.Println(strings.Join(lines, "\n"))
}

// configFormatHelp is org.rogach.scallop.Formatter.format.
func configFormatHelp(options []*configCliOption, width int) string {
	const columnPadding = 3
	const indent = 2

	argPadding := func(o *configCliOption) int {
		if strings.HasPrefix(o.argLine, "--") {
			return 4
		}
		return 0
	}
	argWidth := 0
	for _, o := range options {
		argWidth = max(argWidth, argPadding(o)+len(o.argLine))
	}
	totalIndent := argWidth + columnPadding + indent

	var lines []string
	for _, o := range options {
		var text []string
		if o.descr != "" {
			for _, l := range configJavaSplit(o.descr, "\n") {
				for _, wrapped := range configWrap(configJavaSplit(l, " "), width-totalIndent) {
					text = append(text, strings.Repeat(" ", totalIndent)+wrapped)
				}
			}
		}
		argStr := strings.Repeat(" ", indent+argPadding(o)) + o.argLine
		if len(text) == 0 {
			lines = append(lines, argStr)
			continue
		}
		lines = append(lines, argStr+text[0][len(argStr):])
		lines = append(lines, text[1:]...)
	}
	return strings.Join(lines, "\n")
}

// configWrap carefully wraps the text to the needed width.
func configWrap(words []string, width int) []string {
	text := []string{""}
	for _, w := range words {
		last := len(text) - 1
		if len(text[last])+1+len(w) <= width {
			text[last] += w + " "
		} else if len(text[last])+len(w) <= width {
			text[last] += w
		} else {
			text = append(text, w+" ")
		}
	}
	return text
}

/* Exceptions */

// configHelp is org.rogach.scallop.exceptions.Help: thrown when user requested help output (via "--help").
type configHelp struct{ rt.Throwable }

func newConfigHelp() *configHelp {
	return &configHelp{rt.NewThrowable("org.rogach.scallop.exceptions.Help", "")}
}

// configScallopException is org.rogach.scallop.exceptions.ScallopException: the parent class for all
// exceptions thrown by the option parsing. The subclasses differ in their name only.
type configScallopException struct{ rt.Throwable }

func newConfigScallopException(name string, message string) *configScallopException {
	return &configScallopException{rt.NewThrowable("org.rogach.scallop.exceptions."+name, message)}
}

func newConfigUnknownOption(optionName string) *configScallopException {
	return newConfigScallopException("UnknownOption", fmt.Sprintf("Unknown option '%s'", optionName))
}

func newConfigWrongOptionFormat(optionName string, args string, msg string) *configScallopException {
	return newConfigScallopException("WrongOptionFormat", fmt.Sprintf("Bad arguments for option '%s': '%s' - %s", optionName, args, msg))
}

func newConfigRequiredOptionNotFound(name string) *configScallopException {
	return newConfigScallopException("RequiredOptionNotFound", fmt.Sprintf("Required option '%s' not found", name))
}

// configNumberFormatException is java.lang.NumberFormatException.
type configNumberFormatException struct{ rt.Throwable }

/* String conversions with the behaviour of the Scala/Java standard library */

// configToInt is String.toInt. Like Integer.parseInt, it accepts every decimal digit of the Basic Multilingual Plane.
func configToInt(s string) int {
	ascii := strings.Map(func(r rune) rune {
		for _, digits := range unicode.Nd.R16 {
			if rune(digits.Lo) <= r && r <= rune(digits.Hi) {
				return '0' + (r-rune(digits.Lo))%10
			}
		}
		return r
	}, s)
	n, err := strconv.ParseInt(ascii, 10, 32)
	if err != nil {
		panic(&configNumberFormatException{rt.NewThrowable("java.lang.NumberFormatException", "For input string: \""+s+"\"")})
	}
	return int(n)
}

// configEnumApply is Enumeration.apply(id).
func configEnumApply(values []*rt.EnumValue, id int) *rt.EnumValue {
	for _, v := range values {
		if v.Id() == id {
			return v
		}
	}
	panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: %d", id)))
}

var configFloatSyntax = regexp.MustCompile(`^[+-]?(?:NaN|Infinity|(?:(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?|0[xX](?:[0-9a-fA-F]+\.?|[0-9a-fA-F]*\.[0-9a-fA-F]+)[pP][+-]?\d+)[fFdD]?)$`)

// configParseFloat is Try(s.toFloat).toOption.
func configParseFloat(s string) (float32, bool) {
	s = configJavaTrim(s)
	if !configFloatSyntax.MatchString(s) {
		return 0, false
	}
	if strings.HasSuffix(s, "NaN") {
		return float32(math.NaN()), true
	}
	if !strings.HasSuffix(s, "Infinity") {
		s = strings.TrimRight(s, "fFdD")
	}
	// Numbers that are out of range become infinite, as in Java.
	f, _ := strconv.ParseFloat(s, 32)
	return float32(f), true
}

// configFloatToString is Float.toString for the magnitudes that Java prints without an exponent.
func configFloatToString(f float32) string {
	s := strconv.FormatFloat(float64(f), 'f', -1, 32)
	if !strings.Contains(s, ".") {
		s += ".0"
	}
	return s
}

// configJavaTrim is String.trim: it removes leading and trailing characters up to U+0020.
func configJavaTrim(s string) string {
	return strings.TrimFunc(s, func(r rune) bool { return r <= ' ' })
}

// configJavaSplit is String.split for a literal separator: trailing empty strings are not included.
func configJavaSplit(s string, sep string) []string {
	return configDropTrailingEmpty(s, strings.Split(s, sep))
}

// configSplitUnescaped is split("(?<!\\\\)" + sep): it splits at separators not preceded by a backslash.
func configSplitUnescaped(s string, sep byte) []string {
	var parts []string
	start := 0
	for i := 0; i < len(s); i++ {
		if s[i] == sep && (i == 0 || s[i-1] != '\\') {
			parts = append(parts, s[start:i])
			start = i + 1
		}
	}
	return configDropTrailingEmpty(s, append(parts, s[start:]))
}

// configDropTrailingEmpty removes trailing empty strings, unless the separator did not occur in s at all.
func configDropTrailingEmpty(s string, parts []string) []string {
	if len(parts) == 1 {
		return []string{s}
	}
	for len(parts) > 0 && parts[len(parts)-1] == "" {
		parts = parts[:len(parts)-1]
	}
	return parts
}
