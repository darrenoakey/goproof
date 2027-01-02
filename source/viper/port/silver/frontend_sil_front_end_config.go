// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/frontend/SilFrontEndConfig.scala

package silver

import (
	"fmt"
	"io"
	"os"
	"sort"
	"strings"
	"unicode"

	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/scallop"
)

// SilFrontendConfig is the configuration of a Viper front-end (upstream: abstract class
// SilFrontendConfig(args: Seq[String], private var projectName: String) extends ScallopConf(args)).
//
// The members of the superclass ScallopConf (org.rogach.scallop 4.0.4) that this class relies on are at the
// end of this file: argument parsing, verify, validateOpt and printHelp.
type SilFrontendConfig interface {
	Is_SilFrontendConfig()
	// ProjectName is the private var projectName of the constructor.
	ProjectName() string
	SetProjectName(v string)
	// Error is None if there has no error occurred during command-line parsing, and an error message otherwise.
	Error() rt.Option[string]
	SetError(e rt.Option[string])
	// Exit is def exit: Boolean = _printHelp || parseOnly.toOption.getOrElse(_exit)
	Exit() bool

	ParseOnly() ScallopOption[bool]
	File() ScallopOption[string]
	Dependencies() ScallopOption[bool]
	NoTiming() ScallopOption[bool]
	Select() ScallopOption[string]
	IgnoreFile() ScallopOption[bool]
	DisableCaching() ScallopOption[bool]
	IdeModeAdvanced() ScallopOption[bool]
	EnableSmokeDetection() ScallopOption[bool]
	DisableDefaultPlugins() ScallopOption[bool]
	Plugin() ScallopOption[string]
	Counterexample() ScallopOption[CounterexampleModel]
	DisableTerminationPlugin() ScallopOption[bool]
	DisableAdtPlugin() ScallopOption[bool]
	AssumeInjectivityOnInhale() ScallopOption[bool]
	RespectFunctionPrePermAmounts() ScallopOption[bool]
	SubmitForEvaluation() ScallopOption[bool]
	ReportPartialResults() ScallopOption[bool]

	ValidateFileOpt(optionName string, filepath string) rt.Either[string, struct{}]
	ValidateFileOpt2(option ScallopOption[string])
	OnError(e error)
}

// ScallopOption is org.rogach.scallop.ScallopOption[T].
type ScallopOption[T any] struct {
    source *scallop.SourceScallopOption[T]
    sourceInt *scallop.SourceScallopOption[int32]
	v        T
	ok       bool
	name     string
	supplied bool
	// failure is the exception that ended the parsing of the command line, if any. Scallop parses in a lazy val,
	// so that every later access to an option parses again and throws the same exception.
	failure error
}

func NewScallopOption[T any](v T, ok bool) ScallopOption[T] {
	return ScallopOption[T]{v: v, ok: ok, supplied: ok}
}

// NewFailedScallopOption is an option of a command line that could not be parsed: every access throws failure.
func NewFailedScallopOption[T any](name string, failure error) ScallopOption[T] {
	return ScallopOption[T]{name: name, failure: failure}
}

func (o ScallopOption[T]) checkParsed() {
	if o.failure != nil {
		panic(o.failure)
	}
}

// Name is ScallopOption.name.
func (o ScallopOption[T]) Name() string {
    if o.source!=nil || o.sourceInt!=nil { return o.sourceName() }
    return o.name
}

// Apply is ScallopOption.apply(): the value, failing when the option was not supplied.
func (o ScallopOption[T]) Apply() T {
    if o.source!=nil || o.sourceInt!=nil { return o.sourceApply() }
	o.checkParsed()
	if !o.ok {
		panic(rt.NewNoSuchElementException("None.get"))
	}
	return o.v
}

// ToOption is ScallopOption.toOption: Option[T].
func (o ScallopOption[T]) ToOption() rt.Option[T] {
    o.requireOrdinaryOptionProjection()
	o.checkParsed()
	if o.ok {
		return rt.Some(o.v)
	}
	return rt.None[T]()
}

// GetOrElse is ScallopOption.getOrElse.
func (o ScallopOption[T]) GetOrElse(f func() T) T {
    o.requireOrdinaryOptionProjection()
	o.checkParsed()
	if o.ok {
		return o.v
	}
	return f()
}

// IsDefined is ScallopOption.isDefined.
func (o ScallopOption[T]) IsDefined() bool {
    if o.source!=nil || o.sourceInt!=nil { return o.sourceIsDefined() }
	o.checkParsed()
	return o.ok
}

// IsSupplied is ScallopOption.isSupplied: the value was given explicitly and is not the default.
func (o ScallopOption[T]) IsSupplied() bool {
    if o.source!=nil || o.sourceInt!=nil { return o.sourceIsSupplied() }
	o.checkParsed()
	return o.supplied
}

// Get is ScallopOption.apply.
func (o ScallopOption[T]) Get() T { return o.Apply() }

// SilFrontendConfigBase holds the state and option parsing shared by front-end configurations.
type SilFrontendConfigBase struct {
	rt.SelfHolder
	args        []string
	projectName string
	// error_ stands for the var error: Option[String] = None.
	error_ rt.Option[string]
	// _exit is the private var _exit = false.
	exit_ bool
	// _printHelp is the private var _printHelp = false.
	printHelp bool

	parseOnly                  ScallopOption[bool]
	file                       ScallopOption[string]
	dependencies               ScallopOption[bool]
	noTiming                   ScallopOption[bool]
	select_                    ScallopOption[string]
	ignoreFile                 ScallopOption[bool]
	disableCaching             ScallopOption[bool]
	ideModeAdvanced            ScallopOption[bool]
	enableSmokeDetection       ScallopOption[bool]
	disableDefaultPlugins      ScallopOption[bool]
	plugin                     ScallopOption[string]
	counterexample             ScallopOption[CounterexampleModel]
	disableTerminationPlugin   ScallopOption[bool]
	disableAdtPlugin           ScallopOption[bool]
	assumeInjectivityOnInhale  ScallopOption[bool]
	respectFunctionPrePermAmts ScallopOption[bool]
	submitForEvaluation        ScallopOption[bool]
	reportPartialResults       ScallopOption[bool]

	// opts are the option definitions of the ScallopConf, in source order.
	opts []*silFrontendConfigOption
	// parsed are the option invocations found on the command line.
	parsed []silFrontendConfigParsed
	// validations are the functions registered with validateOpt.
	validations []func() rt.Either[string, struct{}]
}

// NewSilFrontendConfigBase defines the options and computes their values from args. A subclass then calls
// InitSelf and Verify, like the Scala subclasses call verify(). Problems with args are reported by Verify only;
// Silicon's Config parses and verifies the command line itself and hands over the well-formed arguments.
func NewSilFrontendConfigBase(args []string, projectName string) *SilFrontendConfigBase {
	c := &SilFrontendConfigBase{
		args:        args,
		projectName: projectName,
		error_:      rt.None[string](),
	}
	c.InitSelf(c)
	c.defineOptions()
	c.validations = append(c.validations, c.ValidateOptFileIgnoreFile)
	_ = c.parseArgs(args)
	return c
}

// defineOptions holds the option definitions of the Scala constructor, in source order.
func (c *SilFrontendConfigBase) defineOptions() {
	silFrontendConfigDefine(c, &c.parseOnly, "parseOnly", "Exit right after parsing the program", true, rt.Some(false), true, nil)
	file := silFrontendConfigDefine(c, &c.file, "file", "The file to verify.", false, rt.None[string](), false, silFrontendConfigString)
	file.positional, file.argLine = true, "file (required)"
	silFrontendConfigDefine(c, &c.dependencies, "dependencies", "Print full information about dependencies.", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.noTiming, "no-timing", "Don't display timing information", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.select_, "select", "Selects specific Viper methods, functions and predicates to be be verified along with the necessary " +
		"dependencies. All other parts of the given Viper program will be ignored. " +
		"The expected format is a list of method/function/predicate names separated by commas, e.g., name1,name2,name3.", false, rt.None[string](), true, silFrontendConfigString)
	silFrontendConfigDefine(c, &c.ignoreFile, "ignoreFile", "Ignore the file (in particular, don't check that it can actually be read).", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.disableCaching, "disableCaching", "Used for ViperServer. Cache verification errors to speed up the" +
		"verification process", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.ideModeAdvanced, "ideModeAdvanced", "Used for symbolic execution debugging in ViperIDE. Produce the symbolic execution " +
		"log report.", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.enableSmokeDetection, "enableSmokeDetection", "Enable smoke detection (if enabled, refute false statements are inserted in the code in order to detect unsound specifications).", true, rt.Some(false), false, nil)
	silFrontendConfigDefine(c, &c.disableDefaultPlugins, "disableDefaultPlugins", "Deactivate all default plugins.", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.plugin, "plugin", "Load plugin(s) with given class name(s). Several plugins can be separated by ':'. " +
		"The fully qualified class name of the plugin should be specified.", false, rt.None[string](), false, silFrontendConfigString)
	silFrontendConfigDefine(c, &c.counterexample, "counterexample", "Return counterexample for errors. Pass 'resolved' for the human-readable backend-independent " +
		"counterexample (heap resources bound to their AST nodes), or 'raw' for the backend-independent " +
		"counterexample with heap resources keyed by backend-internal identifiers. The following are legacy " +
		"formats: 'native' for returning the native model from the backend, 'variables' for returning a model " +
		"of all local Viper variables, and 'mapped' (only available on Silicon) for returning a model with Ref " +
		"variables resolved to object-like structures.", false, rt.None[CounterexampleModel](), false, counterexampleModelFromString)
	silFrontendConfigDefine(c, &c.disableTerminationPlugin, "disableTerminationPlugin", "Disable the termination plugin, which adds termination checks to functions, " +
		"methods and loops.", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.disableAdtPlugin, "disableAdtPlugin", "Disable the ADT plugin, which adds support for ADTs as a built-in type.", true, rt.Some(false), true, nil)
	silFrontendConfigDefine(c, &c.assumeInjectivityOnInhale, "assumeInjectivityOnInhale", "Assumes injectivity of the receiver expression when inhaling quantified permissions, instead of checking it.", true, rt.Some(false), false, nil)
	silFrontendConfigDefine(c, &c.respectFunctionPrePermAmts, "respectFunctionPrePermAmounts", "Respects precise permission amounts in function preconditions instead of only checking read access.", true, rt.Some(false), false, nil)
	silFrontendConfigDefine(c, &c.submitForEvaluation, "submitForEvaluation", "Whether to allow storing the current program for future evaluation.", true, rt.Some(false), false, nil)
	silFrontendConfigDefine(c, &c.reportPartialResults, "reportPartialResults", "Whether to report partial verification success and failure for individual members and branches via the StdIOReporter.", true, rt.Some(false), false, nil)
}

// counterexampleModelFromString is the function given to singleArgConverter for the counterexample option.
func counterexampleModelFromString(i string) CounterexampleModel {
	switch i {
	case "native":
		return NativeModel
	case "variables":
		return VariablesModel
	case "mapped":
		return MappedModel
	case "resolved":
		return ResolvedModel
	case "raw":
		return RawModel
	}
	panic(rt.NewIllegalArgumentException("Unsupported counterexample model provided. Expected 'resolved', 'raw', 'native', 'variables' or 'mapped' but got " + i))
}

func (*SilFrontendConfigBase) Is_SilFrontendConfig() {}
func (c *SilFrontendConfigBase) ProjectName() string { return c.projectName }
func (c *SilFrontendConfigBase) SetProjectName(v string) {
	c.projectName = v
}

// Error is the var error: Option[String] = None.
func (c *SilFrontendConfigBase) Error() rt.Option[string] { return c.error_ }
func (c *SilFrontendConfigBase) SetError(e rt.Option[string]) {
	c.error_ = e
}

// Exit is def exit: Boolean = _printHelp || parseOnly.toOption.getOrElse(_exit)
func (c *SilFrontendConfigBase) Exit() bool {
	if c.printHelp {
		return true
	}
	return c.parseOnly.ToOption().GetOrElse(func() bool { return c.exit_ })
}

func (c *SilFrontendConfigBase) ParseOnly() ScallopOption[bool] { return c.parseOnly }
func (c *SilFrontendConfigBase) File() ScallopOption[string]    { return c.file }
func (c *SilFrontendConfigBase) Dependencies() ScallopOption[bool] {
	return c.dependencies
}
func (c *SilFrontendConfigBase) NoTiming() ScallopOption[bool] { return c.noTiming }
func (c *SilFrontendConfigBase) Select() ScallopOption[string] { return c.select_ }
func (c *SilFrontendConfigBase) IgnoreFile() ScallopOption[bool] {
	return c.ignoreFile
}
func (c *SilFrontendConfigBase) DisableCaching() ScallopOption[bool] {
	return c.disableCaching
}
func (c *SilFrontendConfigBase) IdeModeAdvanced() ScallopOption[bool] {
	return c.ideModeAdvanced
}
func (c *SilFrontendConfigBase) EnableSmokeDetection() ScallopOption[bool] {
	return c.enableSmokeDetection
}
func (c *SilFrontendConfigBase) DisableDefaultPlugins() ScallopOption[bool] {
	return c.disableDefaultPlugins
}
func (c *SilFrontendConfigBase) Plugin() ScallopOption[string] { return c.plugin }
func (c *SilFrontendConfigBase) Counterexample() ScallopOption[CounterexampleModel] {
	return c.counterexample
}
func (c *SilFrontendConfigBase) DisableTerminationPlugin() ScallopOption[bool] {
	return c.disableTerminationPlugin
}
func (c *SilFrontendConfigBase) DisableAdtPlugin() ScallopOption[bool] {
	return c.disableAdtPlugin
}
func (c *SilFrontendConfigBase) AssumeInjectivityOnInhale() ScallopOption[bool] {
	return c.assumeInjectivityOnInhale
}
func (c *SilFrontendConfigBase) RespectFunctionPrePermAmounts() ScallopOption[bool] {
	return c.respectFunctionPrePermAmts
}
func (c *SilFrontendConfigBase) SubmitForEvaluation() ScallopOption[bool] {
	return c.submitForEvaluation
}
func (c *SilFrontendConfigBase) ReportPartialResults() ScallopOption[bool] {
	return c.reportPartialResults
}

// ValidateFileOpt is the protected def validateFileOpt(optionName, filepath): Either[String, Unit].
func (*SilFrontendConfigBase) ValidateFileOpt(optionName string, filepath string) rt.Either[string, struct{}] {
	path := rt.NewPath(filepath)
	if !path.IsFile() {
		return rt.Left[string, struct{}]("Cannot find file '" + filepath + "' from '" + optionName + "' argument")
	}
	f, err := os.Open(path.String())
	if err != nil {
		return rt.Left[string, struct{}]("Cannot read from file '" + filepath + "' from '" + optionName + "' argument'")
	}
	f.Close()
	return rt.Right[string, struct{}](struct{}{})
}

// ValidateFileOpt2 is the protected def validateFileOpt(option: ScallopOption[String]): Unit.
// It registers the validation, which verify() runs.
func (c *SilFrontendConfigBase) ValidateFileOpt2(option ScallopOption[string]) {
	c.validations = append(c.validations, func() rt.Either[string, struct{}] {
		if filepath, ok := option.ToOption().Unpack(); ok {
			return c.Self().(SilFrontendConfig).ValidateFileOpt(option.Name(), filepath)
		}
		return rt.Right[string, struct{}](struct{}{})
	})
}

/* Error handling */

// OnError is override def onError(e: Throwable): Unit. `case Version` cannot occur, since no version string is
// ever configured with ScallopConf.version.
func (c *SilFrontendConfigBase) OnError(e error) {
	c.exit_ = true

	switch x := e.(type) {
	case *silFrontendConfigHelp:
		c.printHelp = true
		c.printHelpText(120)
	case *silFrontendConfigScallopException:
		c.error_ = rt.Some(x.GetMessage())
	default:
		panic(e)
	}
}

// ValidateOptFileIgnoreFile is the validateOpt(file, ignoreFile) callback of the Scala constructor:
//
//	case (_, Some(true)) => Right(())
//	case (Some(filepath), _) => validateFileOpt(file.name, filepath)
//	case (optFile, optIgnoreFile) => sys.error(s"Unexpected combination of options ${file.name} ($optFile) and ${ignoreFile.name} ($optIgnoreFile)")
func (c *SilFrontendConfigBase) ValidateOptFileIgnoreFile() rt.Either[string, struct{}] {
	optFile := c.file.ToOption()
	optIgnoreFile := c.ignoreFile.ToOption()
	if ignore, ok := optIgnoreFile.Unpack(); ok && ignore {
		return rt.Right[string, struct{}](struct{}{})
	}
	if filepath, ok := optFile.Unpack(); ok {
		return c.Self().(SilFrontendConfig).ValidateFileOpt("file", filepath)
	}
	panic(rt.NewRuntimeException("Unexpected combination of options file (" + rt.Str(optFile) + ") and ignoreFile (" + rt.Str(optIgnoreFile) + ")"))
}

// Banner is the banner(...) call of the Scala constructor.
func (c *SilFrontendConfigBase) Banner() string {
	return "Usage: " + c.projectName + " [options] <file>\n\nOptions:"
}

// CounterexampleModel is the trait CounterexampleModel.
type CounterexampleModel interface {
	Is_CounterexampleModel()
}

// NativeModelT is the case object NativeModel.
type NativeModelT struct{ _ byte }

var NativeModel = &NativeModelT{}

func (*NativeModelT) Is_CounterexampleModel() {}
func (*NativeModelT) ProductPrefix() string   { return "NativeModel" }
func (*NativeModelT) ProductElements() []any  { return nil }

// VariablesModelT is the case object VariablesModel.
type VariablesModelT struct{ _ byte }

var VariablesModel = &VariablesModelT{}

func (*VariablesModelT) Is_CounterexampleModel() {}
func (*VariablesModelT) ProductPrefix() string   { return "VariablesModel" }
func (*VariablesModelT) ProductElements() []any  { return nil }

// MappedModelT is the case object MappedModel.
type MappedModelT struct{ _ byte }

var MappedModel = &MappedModelT{}

func (*MappedModelT) Is_CounterexampleModel() {}
func (*MappedModelT) ProductPrefix() string   { return "MappedModel" }
func (*MappedModelT) ProductElements() []any  { return nil }

// RawModelT is the case object RawModel.
type RawModelT struct{ _ byte }

var RawModel = &RawModelT{}

func (*RawModelT) Is_CounterexampleModel() {}
func (*RawModelT) ProductPrefix() string   { return "RawModel" }
func (*RawModelT) ProductElements() []any  { return nil }

// ResolvedModelT is the case object ResolvedModel.
type ResolvedModelT struct{ _ byte }

var ResolvedModel = &ResolvedModelT{}

func (*ResolvedModelT) Is_CounterexampleModel() {}
func (*ResolvedModelT) ProductPrefix() string   { return "ResolvedModel" }
func (*ResolvedModelT) ProductElements() []any  { return nil }

/* org.rogach.scallop.ScallopConf, for the kinds of options defined above: flags, options with a single
 * argument, and one required trailing argument. None of them has a short name.
 */

// silFrontendConfigOption is org.rogach.scallop.CliOption, with the value type hidden in the functions.
type silFrontendConfigOption struct {
	name       string
	descr      string
	argLine    string
	flag       bool
	positional bool
	hidden     bool
	// parse runs the converter: Left(message), or Right(whether a value was found).
	parse func(calls [][]string) rt.Either[string, bool]
	// assign stores the converted value, or else the default, in the field of the configuration.
	assign func(calls [][]string)
	// fail makes every later access to the option throw e.
	fail func(e error)
}

// silFrontendConfigParsed is an option invocation found on the command line.
type silFrontendConfigParsed struct {
	option *silFrontendConfigOption
	args   []string
}

// silFrontendConfigDefine is ScallopConf.opt[A](name, descr, default, noshort = true, hidden)(conv). A flag uses
// scallop's flagConverter, every other option singleArgConverter(conv).
func silFrontendConfigDefine[A any](c *SilFrontendConfigBase, target *ScallopOption[A], name string, descr string, flag bool, dflt rt.Option[A], hidden bool, conv func(string) A) *silFrontendConfigOption {
	set := func(v rt.Option[A], supplied bool) {
		x, ok := v.Unpack()
		*target = ScallopOption[A]{v: x, ok: ok, name: name, supplied: supplied}
	}
	set(dflt, false)
	convert := func(calls [][]string) rt.Either[string, rt.Option[A]] {
		switch {
		case len(calls) == 0:
			return rt.Right[string, rt.Option[A]](rt.None[A]())
		case flag && len(calls) == 1 && len(calls[0]) == 0:
			return rt.Right[string, rt.Option[A]](rt.Some(rt.As[A](true)))
		case flag:
			return rt.Left[string, rt.Option[A]]("too many arguments for flag option")
		case len(calls) == 1 && len(calls[0]) == 1:
			return rt.TryCatch(func() rt.Either[string, rt.Option[A]] {
				return rt.Right[string, rt.Option[A]](rt.Some(conv(calls[0][0])))
			}, func(e error) (rt.Either[string, rt.Option[A]], bool) {
				return rt.Left[string, rt.Option[A]](e.Error()), true
			}, nil)
		}
		return rt.Left[string, rt.Option[A]]("you should provide exactly one argument for this option")
	}
	o := &silFrontendConfigOption{
		name:    name,
		descr:   descr,
		argLine: "--" + name,
		flag:    flag,
		hidden:  hidden,
		parse: func(calls [][]string) rt.Either[string, bool] {
			r := convert(calls)
			if r.IsLeft() {
				return rt.Left[string, bool](r.LeftGet())
			}
			return rt.Right[string, bool](r.RightGet().IsDefined())
		},
		assign: func(calls [][]string) {
			r := convert(calls)
			switch {
			case r.IsLeft():
				set(rt.None[A](), false)
			case r.RightGet().IsDefined():
				set(r.RightGet(), true)
			default:
				set(dflt, false)
			}
		},
		fail: func(e error) { *target = NewFailedScallopOption[A](name, e) },
	}
	if !flag {
		o.argLine += "  <arg>"
	}
	c.opts = append(c.opts, o)
	return o
}

// silFrontendConfigString is the function of scallop's stringConverter.
func silFrontendConfigString(s string) string { return s }

// callsOf returns the arguments of every invocation of an option.
func (c *SilFrontendConfigBase) callsOf(o *silFrontendConfigOption) [][]string {
	var calls [][]string
	for _, p := range c.parsed {
		if p.option == o {
			calls = append(calls, p.args)
		}
	}
	return calls
}

// parseArgs parses the arguments and assigns all option values. It returns the scallop exception, if any; the
// options recognised before that keep their values.
func (c *SilFrontendConfigBase) parseArgs(args []string) error {
	c.parsed = nil
	err := rt.TryCatch(func() error {
		c.parseOptions(args)
		return nil
	}, func(e error) (error, bool) { return e, true }, nil)
	for _, o := range c.opts {
		o.assign(c.callsOf(o))
	}
	return err
}

// FailOptions makes every later access to an option throw e, the exception that ended the parsing of the command line.
func (c *SilFrontendConfigBase) FailOptions(e error) {
	for _, o := range c.opts {
		o.fail(e)
	}
}

// parseOptions is Scallop.parse. There are no number-only options, so arguments like -5 are trailing ones.
func (c *SilFrontendConfigBase) parseOptions(args []string) {
	add := func(o *silFrontendConfigOption, args []string) {
		c.parsed = append(c.parsed, silFrontendConfigParsed{option: o, args: args})
	}
	help := silFrontendConfigHelpOption()
	var leadingArgs []string

next:
	for len(args) > 0 {
		head, tail := args[0], args[1:]
		if head == "--" {
			// separator overrides any options that may follow, all remaining arguments go into trailing arguments
			c.parseTrailing(rt.Concat(leadingArgs, tail))
			return
		}
		if !silFrontendConfigIsOptionName(head) {
			// head is not an option, so it is a "leading trailing argument":
			// trailing argument that may be followed by some options
			leadingArgs = append(leadingArgs, head)
			args = tail
			continue
		}

		var option *silFrontendConfigOption
		if strings.HasPrefix(head, "--") {
			// parse --arg=value option style
			for _, o := range c.opts {
				if !o.positional && strings.HasPrefix(head, "--"+o.name+"=") {
					add(o, []string{head[len("--"+o.name+"="):]})
					args = tail
					continue next
				}
			}
			// parse --arg value... option style
			for _, o := range c.opts {
				if !o.positional && head[2:] == o.name {
					option = o
					break
				}
			}
			if option == nil {
				if head[2:] != help.name {
					panic(newSilFrontendConfigUnknownOption(head[2:]))
				}
				option = help
			}
		} else {
			chars := []rune(head)
			if chars[1] != 'h' {
				panic(newSilFrontendConfigUnknownOption(string(chars[1])))
			}
			option = help
			if len(chars) > 2 {
				args = rt.Concat([]string{"-h", "-" + string(chars[2:])}, tail)
				continue
			}
		}

		matched := 0
		if !option.flag {
			if len(tail) == 0 {
				panic(newSilFrontendConfigWrongOptionFormat(option.name, "", "you should provide exactly one argument"))
			}
			matched = 1
		}
		add(option, tail[:matched:matched])
		args = tail[matched:]
		if len(args) == 0 {
			// the last option is parsed together with the trailing arguments
			c.parseTrailing(leadingArgs)
			return
		}
	}

	if len(leadingArgs) > 0 {
		// only trailing args left - proceed to trailing args parsing
		c.parseTrailing(leadingArgs)
	}
}

// parseTrailing is TrailingArgumentsParser.parse for the single required trailing argument `file`.
func (c *SilFrontendConfigBase) parseTrailing(args []string) {
	for _, o := range c.opts {
		if o.positional {
			if len(args) == 0 {
				panic(newSilFrontendConfigRequiredOptionNotFound(o.name))
			}
			c.parsed = append(c.parsed, silFrontendConfigParsed{option: o, args: args[:1:1]})
			args = args[1:]
		}
	}
	if len(args) > 0 {
		panic(newSilFrontendConfigScallopException("ExcessArguments",
			fmt.Sprintf("Excess arguments provided: '%s'", strings.Join(args, " "))))
	}
}

// Verify is ScallopConf.verify(): it parses the arguments, computes all option values and runs the validations.
func (c *SilFrontendConfigBase) Verify() {
	rt.TryCatch(func() struct{} {
		err := rt.TryCatch(func() error {
			return c.parseArgs(silFrontendConfigLoadArgList(c.args))
		}, func(e error) (error, bool) { return e, true }, nil)
		if err != nil {
			c.FailOptions(err)
		}
		// Help is only shown if it is requested by the very first argument. It takes precedence over all errors in
		// the arguments.
		if len(c.args) > 0 && (c.args[0] == "--help" || c.args[0] == "-h") {
			panic(newSilFrontendConfigHelp())
		}
		if err != nil {
			panic(err)
		}
		// make sure that all present arguments are in proper format and all required ones are present
		for _, o := range c.opts {
			calls := c.callsOf(o)
			res := o.parse(calls)
			if res.IsLeft() {
				args := rt.Map1(calls, func(call []string) string { return strings.Join(call, " ") })
				panic(newSilFrontendConfigWrongOptionFormat(o.name, strings.Join(args, " "), res.LeftGet()))
			}
			// file is the only required option and has no default
			if o.positional && !res.RightGet() {
				panic(newSilFrontendConfigRequiredOptionNotFound(o.name))
			}
		}
		for _, v := range c.validations {
			if r := v(); r.IsLeft() {
				panic(newSilFrontendConfigScallopException("ValidationFailure", r.LeftGet()))
			}
		}
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		c.Self().(SilFrontendConfig).OnError(e)
		return struct{}{}, true
	}, nil)
}

func silFrontendConfigHelpOption() *silFrontendConfigOption {
	return &silFrontendConfigOption{name: "help", descr: "Show help message", argLine: "-h, --help", flag: true}
}

// printHelpText is ScallopConf.printHelp(): banner, options and trailing arguments, wrapped to the given width.
func (c *SilFrontendConfigBase) printHelpText(width int) {
	fmt.Println(c.Banner())

	var options, trailing []*silFrontendConfigOption
	for _, o := range c.opts {
		if o.positional {
			trailing = append(trailing, o)
		} else if !o.hidden {
			options = append(options, o)
		}
	}
	sort.SliceStable(options, func(i, j int) bool {
		return strings.ToLower(options[i].name) < strings.ToLower(options[j].name)
	})
	options = append(options, silFrontendConfigHelpOption())

	help := silFrontendConfigFormatHelp(options, width) + "\n\n trailing arguments:\n" + silFrontendConfigFormatHelp(trailing, width)

	// remove trailing whitespace
	lines := strings.Split(help, "\n")
	for i, l := range lines {
		lines[i] = strings.TrimRightFunc(l, silFrontendConfigIsWhitespace)
	}
	fmt.Println(strings.Join(lines, "\n"))
}

// silFrontendConfigFormatHelp is org.rogach.scallop.Formatter.format.
func silFrontendConfigFormatHelp(options []*silFrontendConfigOption, width int) string {
	const columnPadding = 3
	const indent = 2

	argPadding := func(o *silFrontendConfigOption) int {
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
			for _, l := range rt.JavaSplit(o.descr, "\n") {
				for _, wrapped := range silFrontendConfigWrap(rt.JavaSplit(l, " "), width-totalIndent) {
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

// silFrontendConfigWrap carefully wraps the text to the needed width.
func silFrontendConfigWrap(words []string, width int) []string {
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

// silFrontendConfigLoadArgList is ScallopArgListLoader.loadArgList: if the first argument is "@file" or "@--", all
// arguments are read from that file or from stdin instead.
func silFrontendConfigLoadArgList(args []string) []string {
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
	tokens, expected := silFrontendConfigTokenize([]rune(string(content)))
	if expected != "" {
		panic(newSilFrontendConfigScallopException("OptionReaderFailure",
			fmt.Sprintf("Unexpected end of file when reading options from %s, expected %s", filename, expected)))
	}
	return tokens
}

// silFrontendConfigTokenize is ArgumentTokenizer.tokenize. It splits the input into individual arg tokens, accounting for
// quotes and whitespace escaping. If the input ends too early, expected tells what is missing. The results
// Failed and "remaining input" of the Scala parser cannot occur: every non-empty rest starts a token.
//
// Tokenisation mechanism should be as similar to shell as possible - content in single quotes
// is passed through as-is, content in double quotes allows escaping of `"` and `\` characters
// via `\` character, and `\` outside quotes can be used to escape any character whatsoever.
func silFrontendConfigTokenize(input []rune) (tokens []string, expected string) {
	i, l := 0, len(input)
	for {
		for i < l && silFrontendConfigIsWhitespace(input[i]) {
			i++
		}
		if i == l {
			return tokens, ""
		}
		var b strings.Builder
		for i < l && !silFrontendConfigIsWhitespace(input[i]) {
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

// silFrontendConfigIsWhitespace is java.lang.Character.isWhitespace.
func silFrontendConfigIsWhitespace(r rune) bool {
	switch {
	case r >= '\t' && r <= '\r', r >= 0x1C && r <= 0x1F:
		return true
	case r == 0x00A0, r == 0x2007, r == 0x202F:
		return false
	}
	return unicode.In(r, unicode.Z)
}

// silFrontendConfigIsOptionName tests whether this string contains option name, not some number.
func silFrontendConfigIsOptionName(s string) bool {
	r := []rune(s)
	// Char.isDigit sees one UTF-16 unit, so digits outside of the BMP do not count.
	return len(r) > 1 && r[0] == '-' && !(r[1] <= 0xFFFF && unicode.IsDigit(r[1]))
}

/* Exceptions */

// silFrontendConfigHelp is org.rogach.scallop.exceptions.Help: thrown when user requested help output (via "--help").
type silFrontendConfigHelp struct{ rt.Throwable }

func newSilFrontendConfigHelp() *silFrontendConfigHelp {
	return &silFrontendConfigHelp{rt.NewThrowable("org.rogach.scallop.exceptions.Help", "")}
}

// silFrontendConfigScallopException is org.rogach.scallop.exceptions.ScallopException: the parent class for all
// exceptions thrown by the option parsing. The subclasses differ in their name only.
type silFrontendConfigScallopException struct{ rt.Throwable }

func newSilFrontendConfigScallopException(name string, message string) *silFrontendConfigScallopException {
	return &silFrontendConfigScallopException{rt.NewThrowable("org.rogach.scallop.exceptions."+name, message)}
}

func newSilFrontendConfigUnknownOption(optionName string) *silFrontendConfigScallopException {
	return newSilFrontendConfigScallopException("UnknownOption", fmt.Sprintf("Unknown option '%s'", optionName))
}

func newSilFrontendConfigWrongOptionFormat(optionName string, args string, msg string) *silFrontendConfigScallopException {
	return newSilFrontendConfigScallopException("WrongOptionFormat", fmt.Sprintf("Bad arguments for option '%s': '%s' - %s", optionName, args, msg))
}

func newSilFrontendConfigRequiredOptionNotFound(name string) *silFrontendConfigScallopException {
	return newSilFrontendConfigScallopException("RequiredOptionNotFound", fmt.Sprintf("Required option '%s' not found", name))
}
