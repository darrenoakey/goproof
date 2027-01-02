// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Config.scala, class ScallopGobraConfig (lines ~1292-1760 of the
// pinned file), with the Scallop 4.0.4 parsing semantics it relies on. Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Scallop source (not in the Gobra tree, read from viper-staging/dependencies/scallop-4.0.4/...):
//   Scallop.scala        parse loop (long/short/grouped/number/"--" handling), verify (help/version first-arg exits),
//                        goParseRest/parseRest, get (converter Left -> WrongOptionFormat), isSupplied
//   ScallopConfBase.scala onError (Help/Version -> print and exit 0), choice / toggle definitions
//   CliOptions.scala     longNames (toggle: name and prefix+name), shortNames (explicit short, else name.head unless noshort)
//   DefaultConverters.scala  flagConverter, singleArgConverter, listArgConverter, numberHandler messages
//   Exceptions.scala     ExcessArguments, UnknownOption, WrongOptionFormat, Help, Version
//
// Scope: all 47 declared options of ScallopGobraConfig (40 opt, 2 toggle, 5 choice) plus the two builtin
// switches --help/-h and --version/-v. No option is removed or stubbed. printSIFVpr is parsed and validated
// exactly like the others but has no InputConfig field (it is unwired in the Scala source too).
//
// Translation notes:
//   - No JVM, no Scallop library. The parser is native Go over []string argv.
//   - Option names used for InputConfigOption.Name are the Scallop option names (e.g. "config", "chop", "overflow",
//     "int32", "includePackages", "experimentalFriendClauses"), because Scala toInputConfigOption takes opt.name.
//     These names appear in validation messages.
//   - Exit behaviour: Scala Compat.exit(0) after printing help or version is reproduced through CLIExitHandler.
//     The default handler prints to stdout and calls os.Exit; a test harness may replace it.
//   - Build version: Scala GoVerifier.version comes from sbt-generated BuildInfo (projectVersion + git revision).
//     That metadata is not in the source tree. CLIBuildVersion is a PROVISIONAL input that the build must set.
//     When unset, the version text says so explicitly; nothing is fabricated.
//
//   - Failures that Scala raises as a ScallopException are returned as *CLIError. Exceptions that Scallop's onError
//     rethrows, or that toInputConfig throws after verify(), are panics carrying *CLIException.
//   - "@file" and "@--" as the first argument load the arguments as ScallopArgListLoader.loadArgList does.
//   - Help layout follows Scallop 4.0.4 ScallopHelpFormatter.scala and Formatter.scala (default width 80).
//
// The Duration grammar of --packageTimeout belongs to ParsePackageTimeout in config.go.
package frontend

import (
	"errors"
	"fmt"
	"io"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"unicode"

	"gobra-direct/util"
)

// ---- results and errors -----------------------------------------------------------------------

// CLIExit is a Scallop Help/Version result: print Output and exit with Code (0 in the pinned source).
type CLIExit struct {
	Code   int
	Output string
}

// ScopedCLIExitOwner is one actual dormant source Main's explicit
// exit-request boundary. No global handler is replaced. The exact
// signal is private, unique to this owner; a foreign panic cannot
// stand in for a help/version/Scallop exit. Request unwinds to that
// Main's retained owner rather than exiting the process mid-launch.
type ScopedCLIExitOwner struct{
    signal *scopedCLIExitSignal
}
type scopedCLIExitSignal struct{
    owner *ScopedCLIExitOwner
    exit CLIExit
}
func (o *ScopedCLIExitOwner) Request(exit CLIExit,printOutput bool){
    if o==nil||o.signal!=nil{util.Violation("scoped CLI exit requires its unused actual Main owner")}
    signal:=&scopedCLIExitSignal{owner:o,exit:exit}
    o.signal=signal
    if printOutput{fmt.Print(exit.Output)}
    panic(signal)
}
func (o *ScopedCLIExitOwner) AcceptedSignal(failure any)(CLIExit,bool){
    signal,ok:=failure.(*scopedCLIExitSignal)
    if !ok||signal==nil||o==nil||signal.owner!=o||signal!=o.signal{return CLIExit{},false}
    return signal.exit,true
}

// CLIError is a Scallop ScallopException (message as Scallop formats it) or a value-level conversion failure.
type CLIError struct {
	Message string
}

func (e *CLIError) Error() string { return e.Message }

// CLIException is a Java exception that is not a ScallopException. Scallop's onError rethrows it (ScallopConfBase.scala,
// `case e => throw e`), and toInputConfig evaluates outside verify(), so the Go parser panics with it.
type CLIException struct {
    Class string
    Message string
    // Exact source provenance only at cliCutInput's decimal Int
    // overflow, not inferred for another NumberFormatException.
    sourceCutInputSelf *CLIException
    sourceCutInputMessage string
}

func (e *CLIException) ScopedSourceCutInputIntOverflow()bool{
    return e!=nil&&e.sourceCutInputSelf==e&&e.Class=="java.lang.NumberFormatException"&&e.Message==e.sourceCutInputMessage
}

func (e *CLIException) Error() string { return e.Message }

// CLIExitHandler is the Scala Compat.exit + println behaviour for help and version. The default prints the output
// to stdout and terminates the process, as the Scala onError does.
var CLIExitHandler = func(e CLIExit) {
	fmt.Print(e.Output)
	os.Exit(e.Code)
}

// CLIBuildVersion is GoVerifier.version (BuildInfo.projectVersion plus revision). PROVISIONAL: it must be injected by
// the build. It is deliberately empty by default, and the version text reports that it is missing.
var CLIBuildVersion string

const (
	cliGobraName  = "Gobra"
	cliCopyright  = "(c) Copyright ETH Zurich 2012 - 2026"
	cliBackendDef = "SILICON"
)

// ---- option table ------------------------------------------------------------------------------

type cliArgType int

const (
	cliArgFlag cliArgType = iota
	cliArgSingle
	cliArgList
)

// cliSetter validates the occurrences of one option (Scallop converter.parse) and writes the InputConfig field.
// name is the Scallop option name; occ is never empty when called.
type cliSetter func(ic *InputConfig, name string, occ []cliOccurrence) error

// cliOccurrence is one parsed invocation: Scallop (invocation, args).
type cliOccurrence struct {
	invocation string
	values     []string
}

type cliOpt struct {
	name          string
	descr         string
	argType       cliArgType
	isToggle      bool
	noshort       bool
	explicitShort rune // 0 if none
	choices       []string
	descrYes      string
	descrNo       string
	set           cliSetter
	// afterVerify holds conversions that Config.scala performs in toInputConfig, i.e. after verify() has checked all options.
	afterVerify func(ic *InputConfig, name string, occ []cliOccurrence)
}

// longNames mirrors Scallop: a toggle answers to its name and to prefix+name ("no"); others to their name.
func (o *cliOpt) longNames() []string {
	if o.isToggle {
		return []string{o.name, "no" + o.name}
	}
	return []string{o.name}
}

// implicitShort mirrors `short.getOrElse(name.head)` unless noshort: the first character of the name.
func (o *cliOpt) implicitShort() rune {
	if o.noshort || o.explicitShort != 0 || o.name == "" {
		return 0
	}
	return rune(o.name[0])
}

// shortNames returns the single short name Scallop would give the option (explicit, else implicit).
func (o *cliOpt) shortName() rune {
	if o.explicitShort != 0 {
		return o.explicitShort
	}
	return o.implicitShort()
}

// ---- converters (Scallop DefaultConverters / ValueConverter semantics) ------------------------

func cliWrongFormat(name string, occ []cliOccurrence, msg string) error {
	parts := make([]string, 0, len(occ))
	for _, o := range occ {
		parts = append(parts, strings.Join(o.values, " "))
	}
	return &CLIError{Message: fmt.Sprintf("Bad arguments for option '%s': '%s' - %s", name, strings.Join(parts, " "), msg)}
}

// cliFlagPresent mirrors flagConverter: one occurrence without values is true; any value is an error.
func cliFlagPresent(name string, occ []cliOccurrence) (bool, error) {
	switch {
	case len(occ) == 0:
		return false, nil
	case len(occ) == 1 && len(occ[0].values) == 0:
		return true, nil
	default:
		return false, cliWrongFormat(name, occ, "too many arguments for flag option")
	}
}

// cliSingleValue mirrors singleArgConverter: exactly one occurrence carrying exactly one value.
func cliSingleValue(name string, occ []cliOccurrence) (string, bool, error) {
	switch {
	case len(occ) == 0:
		return "", false, nil
	case len(occ) == 1 && len(occ[0].values) == 1:
		return occ[0].values[0], true, nil
	default:
		return "", false, cliWrongFormat(name, occ, "you should provide exactly one argument for this option")
	}
}

// cliListValues mirrors listArgConverter: all values concatenated; an empty result is None.
func cliListValues(occ []cliOccurrence) []string {
	var out []string
	for _, o := range occ {
		out = append(out, o.values...)
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// cliChoice mirrors ScallopGobraConfig's choice(...) converter.
func cliChoice(name string, occ []cliOccurrence, choices []string) (string, bool, error) {
	switch {
	case len(occ) == 0:
		return "", false, nil
	case len(occ) == 1 && len(occ[0].values) == 1:
		v := occ[0].values[0]
		for _, c := range choices {
			if c == v {
				return v, true, nil
			}
		}
		return "", false, cliWrongFormat(name, occ, "Expected one of: "+strings.Join(choices, ", "))
	default:
		return "", false, cliWrongFormat(name, occ, "You should provide exactly one argument for this option")
	}
}

// cliToggle mirrors ToggleOption.converter (Scallop CliOptions.scala): name -> true, prefix+name -> false.
func cliToggle(name string, occ []cliOccurrence) (bool, bool, error) {
	switch {
	case len(occ) == 0:
		return false, false, nil
	case len(occ) == 1 && len(occ[0].values) == 0 && occ[0].invocation == name:
		return true, true, nil
	case len(occ) == 1 && len(occ[0].values) == 0 && occ[0].invocation == "no"+name:
		return false, true, nil
	default:
		return false, false, cliWrongFormat(name, occ, "wrong arguments format")
	}
}

// cliFile mirrors the path string of `new File(s)` and `Path.of(s)` on Unix (Scallop package.scala fileConverter):
// repeated separators collapse and a trailing separator is dropped, except for the root.
func cliFile(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		if s[i] == '/' && i > 0 && s[i-1] == '/' {
			continue
		}
		b.WriteByte(s[i])
	}
	out := b.String()
	if len(out) > 1 {
		out = strings.TrimSuffix(out, "/")
	}
	return out
}

// ---- setter builders ---------------------------------------------------------------------------

func cliSetBool(get func(*InputConfig) *InputConfigOption[bool]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		present, err := cliFlagPresent(name, occ)
		if err != nil || !present {
			return err
		}
		*get(ic) = SomeOption(name, true)
		return nil
	}
}

func cliSetToggle(get func(*InputConfig) *InputConfigOption[bool]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		v, present, err := cliToggle(name, occ)
		if err != nil || !present {
			return err
		}
		*get(ic) = SomeOption(name, v)
		return nil
	}
}

func cliSetString(get func(*InputConfig) *InputConfigOption[string]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		v, present, err := cliSingleValue(name, occ)
		if err != nil || !present {
			return err
		}
		*get(ic) = SomeOption(name, v)
		return nil
	}
}

// cliSetFile sets an option that Config.scala declares as opt[File] or opt[Path].
func cliSetFile(get func(*InputConfig) *InputConfigOption[string]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		v, present, err := cliSingleValue(name, occ)
		if err != nil || !present {
			return err
		}
		*get(ic) = SomeOption(name, cliFile(v))
		return nil
	}
}

// cliSetFileList sets an option that Config.scala declares as opt[List[File]].
func cliSetFileList(get func(*InputConfig) *InputConfigOption[[]string]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		vals := cliListValues(occ)
		if vals == nil {
			return nil
		}
		files := make([]string, len(vals))
		for i, v := range vals {
			files[i] = cliFile(v)
		}
		*get(ic) = SomeOption(name, files)
		return nil
	}
}

func cliSetInt(get func(*InputConfig) *InputConfigOption[int]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		v, present, err := cliSingleValue(name, occ)
		if err != nil || !present {
			return err
		}
		// Scallop intConverter uses String.toInt, which is limited to 32 bits.
		n, convErr := strconv.ParseInt(javaDecimalDigits(v), 10, 32)
		if convErr != nil {
			return cliWrongFormat(name, occ, "bad Int value")
		}
		*get(ic) = SomeOption(name, int(n))
		return nil
	}
}

func cliSetStringList(get func(*InputConfig) *InputConfigOption[[]string]) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		if vals := cliListValues(occ); vals != nil {
			*get(ic) = SomeOption(name, vals)
		}
		return nil
	}
}

func cliSetChoice[T any](get func(*InputConfig) *InputConfigOption[T], choices []string, conv func(string) T) cliSetter {
	return func(ic *InputConfig, name string, occ []cliOccurrence) error {
		v, present, err := cliChoice(name, occ, choices)
		if err != nil || !present {
			return err
		}
		*get(ic) = SomeOption(name, conv(v))
		return nil
	}
}

// ---- the 47 options, in ScallopGobraConfig definition order -----------------------------------

var (
	cliBackendChoices        = []string{"SILICON", "CARBON", "VSWITHSILICON", "VSWITHCARBON"}
	cliLogLevelChoices       = []string{"ALL", "TRACE", "DEBUG", "INFO", "WARN", "ERROR", "OFF"}
	cliMoreJoinsChoices      = []string{"all", "impure", "off"}
	cliMceChoices            = []string{"on", "od", "off"}
	cliParseAndTypeChoices   = []string{"LAZY", "SEQUENTIAL", "PARALLEL"}
	cliIncludeDirsDescr      = "Uses the provided directories to perform package-related lookups before falling back to $GOPATH"
	cliInputDescr            = "List of files to verify. Optionally, specific members can be verified by passing their line numbers (e.g. foo.gobra@42,111 corresponds to the members in lines 42 and 111)"
	cliConditionalizeDescr   = "Experimental: if enabled, and if the chosen backend is either SILICON or VSWITHSILICON, silicon will try to reduce the number of symbolic execution paths by conditionalising permission expressions. E.g. \"b ==> acc(x.f, p)\" is rewritten to \"acc(x.f, b ? p : none)\"."
	cliAssumeInjectivityYes  = "Assumes injectivity of the receiver expression when inhaling quantified permissions, instead of checking it, like in Viper versions previous to 2022.02 (default)"
	cliAssumeInjectivityNo   = "Does not assume injectivity on inhales (this will become the default in future versions)"
)

// Scala Regex's extractor matches the entire argument, and Java's default dot
// excludes CR, LF, NEL, LS and PS (unlike Go's default dot).
var cliIsolateRegex = regexp.MustCompile(`\A([^\n\r\x{0085}\x{2028}\x{2029}]*)@(\d+(?:,\d+)*)\z`)

// cliCutInput mirrors ScallopGobraConfig.cutInputWithIdxs, whose mapping runs when toInputConfig reads it. An index
// outside the Int range throws the NumberFormatException of `idxs.split(',').toList.map(_.toInt)`.
func cliCutInput(ic *InputConfig, name string, _ []cliOccurrence) {
	if ic.Input.Value == nil {
		return
	}
	cut := make([]InputFileWithIdxs, 0, len(*ic.Input.Value))
	for _, arg := range *ic.Input.Value {
		m := cliIsolateRegex.FindStringSubmatch(arg)
		if m == nil {
			cut = append(cut, InputFileWithIdxs{File: cliFile(arg)})
			continue
		}
		var idxs []int
		for _, s := range strings.Split(m[2], ",") {
			n, err := strconv.ParseInt(s, 10, 32)
			if err != nil {
				failure:=&CLIException{Class:"java.lang.NumberFormatException",Message:fmt.Sprintf("For input string: \"%s\"",s)}
                failure.sourceCutInputSelf=failure
                failure.sourceCutInputMessage=failure.Message
                panic(failure)
			}
			idxs = append(idxs, int(n))
		}
		cut = append(cut, InputFileWithIdxs{File: cliFile(m[1]), LineNrs: idxs})
	}
	ic.CutInputWithIdxs = SomeOption(name, cut)
}

// cliSpecs returns the option table in definition order. Options are never omitted.
func cliSpecs() []*cliOpt {
	return []*cliOpt{
		{name: "input", descr: cliInputDescr, argType: cliArgList, explicitShort: 'i',
			set:         cliSetStringList(func(ic *InputConfig) *InputConfigOption[[]string] { return &ic.Input }),
			afterVerify: cliCutInput},
		{name: "directory", descr: "List of directories to verify", argType: cliArgList, explicitShort: 'p', set: cliSetFileList(func(ic *InputConfig) *InputConfigOption[[]string] { return &ic.Directory })},
		{name: "recursive", descr: "Verify nested packages recursively", argType: cliArgFlag, explicitShort: 'r', set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.Recursive })},
		{name: "config", descr: "Reads all configuration options from the provided JSON file. The only other permitted CLI option is '--printConfig'.", argType: cliArgSingle, noshort: true, set: cliSetFile(func(ic *InputConfig) *InputConfigOption[string] { return &ic.ConfigFile })},
		{name: "printConfig", descr: "Print the resolved configuration and exit without verifying. Requires '--config'.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.PrintConfig })},
		{name: "projectRoot", descr: "The root directory of the project", argType: cliArgSingle, noshort: true, set: cliSetFile(func(ic *InputConfig) *InputConfigOption[string] { return &ic.ProjectRoot })},
		{name: "includePackages", descr: "Packages to verify. All packages found in the specified directories are verified by default.", argType: cliArgList, noshort: true, set: cliSetStringList(func(ic *InputConfig) *InputConfigOption[[]string] { return &ic.InclPackages })},
		{name: "excludePackages", descr: "Packages to ignore. These packages will not be verified, even if they are found in the specified directories.", argType: cliArgList, noshort: true, set: cliSetStringList(func(ic *InputConfig) *InputConfigOption[[]string] { return &ic.ExclPackages })},
		{name: "gobraDirectory", descr: "Output directory for Gobra", argType: cliArgSingle, explicitShort: 'g', set: cliSetFile(func(ic *InputConfig) *InputConfigOption[string] { return &ic.GobraDirectory })},
		{name: "module", descr: "Name of current module that should be used for resolving imports", argType: cliArgSingle, set: cliSetString(func(ic *InputConfig) *InputConfigOption[string] { return &ic.ModuleName })},
		{name: "include", descr: cliIncludeDirsDescr, argType: cliArgList, explicitShort: 'I', set: cliSetFileList(func(ic *InputConfig) *InputConfigOption[[]string] { return &ic.Include })},
		{name: "backend", descr: "Specifies the used Viper backend. The default is " + cliBackendDef + ".", argType: cliArgSingle, noshort: true, choices: cliBackendChoices,
			set: cliSetChoice(func(ic *InputConfig) *InputConfigOption[ViperBackend] { return &ic.Backend }, cliBackendChoices, func(s string) ViperBackend { return ViperBackend(s) })},
		{name: "debug", descr: "Output additional debug information", argType: cliArgFlag, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.Debug })},
		{name: "logLevel", descr: "Specifies the log level. The default is OFF.", argType: cliArgSingle, noshort: true, choices: cliLogLevelChoices,
			set: func(ic *InputConfig, name string, occ []cliOccurrence) error {
				v, present, err := cliChoice(name, occ, cliLogLevelChoices)
				if err != nil || !present {
					return err
				}
				l, ok := LogLevelByName(v)
				if !ok {
					return cliWrongFormat(name, occ, "Expected one of: "+strings.Join(cliLogLevelChoices, ", "))
				}
				ic.LogLevel = SomeOption(name, l)
				return nil
			}},
		{name: "eraseGhost", descr: "Print the input program without ghost code", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.EraseGhost })},
		{name: "goify", descr: "Print the input program with the ghost code commented out", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.Goify })},
		{name: "unparse", descr: "Print the parsed program", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.Unparse })},
		{name: "printInternal", descr: "Print the internal program representation", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.PrintInternal })},
		{name: "printVpr", descr: "Print the encoded Viper program", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.PrintVpr })},
		// printSIFVpr is parsed and validated like every other option, but Config has no field for it (unwired in Scala too).
		{name: "printSIFVpr", descr: "Print the Viper program emitted by the secure information flow (SIF) plugin", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return new(InputConfigOption[bool]) })},
		{name: "parseOnly", descr: "Perform only the parsing step", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.ParseOnly })},
		{name: "chop", descr: "Number of parts the generated verification condition is split into (at most)", argType: cliArgSingle, noshort: true, set: cliSetInt(func(ic *InputConfig) *InputConfigOption[int] { return &ic.ChoppingUpperBound })},
		{name: "packageTimeout", descr: "Duration till the verification of a package times out", argType: cliArgSingle, noshort: true,
			set: func(ic *InputConfig, name string, occ []cliOccurrence) error {
				_, _, err := cliSingleValue(name, occ)
				return err
			},
			// Scala: packageTimeout.toOption.map(Duration(_)), whose NumberFormatException escapes toInputConfig.
			afterVerify: func(ic *InputConfig, name string, occ []cliOccurrence) {
				d, err := ParsePackageTimeout(occ[0].values[0])
				if err != nil {
					panic(&CLIException{Class: "java.lang.NumberFormatException", Message: err.Error()})
				}
				ic.PackageTimeout = SomeOption(name, d)
			}},
		{name: "z3Exe", descr: "The Z3 executable", argType: cliArgSingle, noshort: true, set: cliSetString(func(ic *InputConfig) *InputConfigOption[string] { return &ic.Z3Exe })},
		{name: "boogieExe", descr: "The Boogie executable", argType: cliArgSingle, noshort: true, set: cliSetString(func(ic *InputConfig) *InputConfigOption[string] { return &ic.BoogieExe })},
		{name: "overflow", isToggle: true, descrYes: "Find expressions that may lead to integer overflow", descrNo: "Do not check for integer overflow (default)", noshort: true, set: cliSetToggle(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.CheckOverflows })},
		{name: "cacheFile", descr: "Cache file to be used by Viper Server", argType: cliArgSingle, noshort: true, set: cliSetFile(func(ic *InputConfig) *InputConfigOption[string] { return &ic.CacheFile })},
		{name: "int32", descr: "Run with 32-bit sized integers (the default is 64-bit ints)", argType: cliArgFlag, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.Int32bit })},
		{name: "onlyFilesWithHeader", descr: "When enabled, Gobra only looks at files that contain the header comment '// +gobra'", argType: cliArgFlag, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.OnlyFilesWithHeader })},
		{name: "checkConsistency", descr: "Perform consistency checks on the generated Viper code", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.CheckConsistency })},
		{name: "assumeInjectivityOnInhale", isToggle: true, descrYes: cliAssumeInjectivityYes, descrNo: cliAssumeInjectivityNo, noshort: true, set: cliSetToggle(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.AssumeInjectivityOnInhale })},
		{name: "parallelizeBranches", descr: "Performs parallel branch verification if the chosen backend is either SILICON or VSWITHSILICON", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.ParallelizeBranches })},
		{name: "conditionalizePermissions", descr: cliConditionalizeDescr, argType: cliArgFlag, explicitShort: 'c', set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.ConditionalizePermissions })},
		{name: "z3APIMode", descr: "When the backend is either SILICON or VSWITHSILICON, silicon will use Z3 via API.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.Z3APIMode })},
		{name: "disableNL", descr: "Disable non-linear integer arithmetics. Non compatible with Carbon", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.DisableNL })},
		{name: "unsafeWildcardOptimization", descr: "Simplify wildcard terms in a way that might be unsafe. Only use this if you know what you are doing! See Silicon PR #756 for details.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.UnsafeWildcardOptimization })},
		{name: "moreJoins", descr: "Specifies if silicon should be run with more joins completely enabled (all), disabled (off), or only for impure conditionals (impure).", argType: cliArgSingle, noshort: true, choices: cliMoreJoinsChoices,
			set: cliSetChoice(func(ic *InputConfig) *InputConfigOption[MoreJoinsMode] { return &ic.MoreJoins }, cliMoreJoinsChoices, func(s string) MoreJoinsMode { return MoreJoinsMode(s) })},
		{name: "mceMode", descr: "Specifies if silicon should be run with more complete exhale enabled (on), disabled (off), or enabled on demand (od).", argType: cliArgSingle, noshort: true, choices: cliMceChoices,
			set: cliSetChoice(func(ic *InputConfig) *InputConfigOption[MCEMode] { return &ic.MceMode }, cliMceChoices, func(s string) MCEMode { return MCEMode(s) })},
		{name: "hyperMode", descr: "Enables the verification of hyper properties (e.g., non-interference), with support for non-low control flow.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.HyperMode })},
		{name: "enableExperimentalHyperFeatures", descr: "Enables certain hyperproperty-related experimental features such as rel expressions.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.EnableExperimentalHyperFeatures })},
		{name: "requireTriggers", descr: "Enforces that all quantifiers have a user-provided trigger.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.RequireTriggers })},
		{name: "noVerify", descr: "Skip the verification step performed after encoding the " + cliGobraName + " program into Viper.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.NoVerify })},
		{name: "noStreamErrors", descr: "Do not stream errors produced by " + cliGobraName + " but instead print them all organized by package in the end.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.NoStreamErrors })},
		{name: "parseAndTypeCheckMode", descr: "Specifies the mode in which parsing and type-checking is performed.", argType: cliArgSingle, noshort: true, choices: cliParseAndTypeChoices,
			set: cliSetChoice(func(ic *InputConfig) *InputConfigOption[util.TaskManagerMode] { return &ic.ParseAndTypeCheckMode }, cliParseAndTypeChoices, cliTaskMode)},
		{name: "disableSetAxiomatization", descr: "Disables set axiomatization in Silicon.", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.DisableSetAxiomatization })},
		{name: "experimentalFriendClauses", descr: "Enables the use of 'friendPkg' clauses (experimental).", argType: cliArgFlag, noshort: true, set: cliSetBool(func(ic *InputConfig) *InputConfigOption[bool] { return &ic.EnableExperimentalFriendClauses })},
		{name: "assertTimeout", descr: "Sets a timeout (in milliseconds) for assert operations performed by Silicon. Does not have any effect on non-Silicon-based backends.", argType: cliArgSingle, noshort: true, set: cliSetInt(func(ic *InputConfig) *InputConfigOption[int] { return &ic.AssertTimeout })},
	}
}

func cliTaskMode(s string) util.TaskManagerMode {
	switch s {
	case "LAZY":
		return util.Lazy
	case "SEQUENTIAL":
		return util.Sequential
	default:
		return util.Parallel
	}
}

// Builtin switches (Scallop Scallop.builtinHelpOpt / builtinVersionOpt). They take no value and have no InputConfig field.
var (
	cliHelpOpt    = &cliOpt{name: "help", descr: "Show help message", argType: cliArgFlag, explicitShort: 'h', set: nil}
	cliVersionOpt = &cliOpt{name: "version", descr: "Show version of this program", argType: cliArgFlag, explicitShort: 'v', set: nil}
)

// ---- parsing (Scallop Scallop.parse / goParseRest / parseRest) -----------------------------------

type cliParsed struct {
	opt *cliOpt
	occ cliOccurrence
}

type cliLastOpt struct {
	opt *cliOpt
	inv string
}

type cliParser struct {
	opts []*cliOpt
}

func newCLIParser() *cliParser {
	return &cliParser{opts: cliSpecs()}
}

// byLong mirrors Scallop lookup for `--name value`: declared options, then the builtin help and version.
func (p *cliParser) byLong(name string) *cliOpt {
	for _, o := range p.opts {
		for _, ln := range o.longNames() {
			if ln == name {
				return o
			}
		}
	}
	if name == "help" {
		return cliHelpOpt
	}
	if name == "version" {
		return cliVersionOpt
	}
	return nil
}

// byShort mirrors getOptionWithShortName: explicit short names first, then implicit ones, then help and version.
func (p *cliParser) byShort(c rune) *cliOpt {
	for _, o := range p.opts {
		if o.explicitShort == c {
			return o
		}
	}
	for _, o := range p.opts {
		if o.explicitShort == 0 && o.implicitShort() == c {
			return o
		}
	}
	if c == cliHelpOpt.explicitShort {
		return cliHelpOpt
	}
	if c == cliVersionOpt.explicitShort {
		return cliVersionOpt
	}
	return nil
}

// cliIsOptionName mirrors Scallop isOptionName: starts with '-', has more than the dash, and is not a negative number.
func cliIsOptionName(s string) bool {
	if !strings.HasPrefix(s, "-") {
		return false
	}
	if len(s) > 1 {
		return !(s[1] >= '0' && s[1] <= '9')
	}
	return false
}

func cliIsArgument(s string) bool { return !cliIsOptionName(s) }

func cliConcat(a []string, b ...string) []string {
	out := make([]string, 0, len(a)+len(b))
	out = append(out, a...)
	return append(out, b...)
}

func cliExcess(args []string) error {
	return &CLIError{Message: fmt.Sprintf("Excess arguments provided: '%s'", strings.Join(args, " "))}
}

// parse mirrors Scallop.parse(acc, args, leadingArgsAcc). Leading arguments are kept in order.
func (p *cliParser) parse(acc []cliParsed, args []string, leading []string) ([]cliParsed, error) {
	if len(args) == 0 {
		if len(leading) == 0 {
			return acc, nil
		}
		rest, err := p.goParseRest(nil, nil, leading)
		return append(acc, rest...), err
	}
	head := args[0]
	if head == "--" {
		// separator: everything after it becomes trailing arguments
		rest, err := p.goParseRest(leading, nil, args[1:])
		return append(acc, rest...), err
	}
	if cliIsOptionName(head) {
		if strings.HasPrefix(head, "--") {
			// --name=value form, searched among declared options only (as Scallop does)
			for _, o := range p.opts {
				for _, ln := range o.longNames() {
					prefix := "--" + ln + "="
					if strings.HasPrefix(head, prefix) {
						occ := cliOccurrence{invocation: ln, values: []string{head[len(prefix):]}}
						return p.parse(append(acc, cliParsed{opt: o, occ: occ}), args[1:], leading)
					}
				}
			}
			name := head[2:]
			o := p.byLong(name)
			if o == nil {
				return nil, &CLIError{Message: fmt.Sprintf("Unknown option '%s'", name)}
			}
			return p.consumeNamed(acc, args, leading, o, name)
		}
		// short form: -x, -x value, or grouped flags such as -abc
		runes := []rune(head)
		c := runes[1]
		o := p.byShort(c)
		if o == nil {
			return nil, &CLIError{Message: fmt.Sprintf("Unknown option '%s'", string(c))}
		}
		if len(runes) == 2 {
			return p.consumeNamed(acc, args, leading, o, string(c))
		}
		second := string(runes[2:])
		// Scala: args.head.take(2) :: args.head.drop(2) :: args.tail (non-flag) or ... :: ("-" + drop(2)) :: args.tail (flag)
		if o.argType != cliArgFlag {
			return p.parse(acc, append([]string{string(runes[:2]), second}, args[1:]...), leading)
		}
		return p.parse(acc, append([]string{string(runes[:2]), "-" + second}, args[1:]...), leading)
	}
	if len(head) >= 2 && head[0] == '-' && strings.Trim(head[1:], "0123456789") == "" {
		// -[0-9]+ : Gobra declares no number option, so this is a leading argument
		return p.parse(acc, args[1:], cliConcat(leading, head))
	}
	return p.parse(acc, args[1:], cliConcat(leading, head))
}

// consumeNamed takes the values of a named option (long or short) and continues, as the Scala long/short branches do.
func (p *cliParser) consumeNamed(acc []cliParsed, args []string, leading []string, o *cliOpt, inv string) ([]cliParsed, error) {
	var matched, remaining []string
	switch o.argType {
	case cliArgFlag:
		remaining = args[1:]
	case cliArgSingle:
		if len(args) > 1 {
			matched = args[1:2]
			remaining = args[2:]
		} else {
			remaining = nil
		}
	case cliArgList:
		n := 1
		for n < len(args) && cliIsArgument(args[n]) {
			n++
		}
		matched = args[1:n]
		remaining = args[n:]
	}
	if len(remaining) == 0 {
		// proceed to trailing args parsing, with this option as the last multi/single/flag
		rest, err := p.goParseRest(leading, &cliLastOpt{opt: o, inv: inv}, args[1:])
		return append(acc, rest...), err
	}
	return p.parse(append(acc, cliParsed{opt: o, occ: cliOccurrence{invocation: inv, values: matched}}), remaining, leading)
}

// goParseRest mirrors Scallop.goParseRest.
func (p *cliParser) goParseRest(leading []string, last *cliLastOpt, trailing []string) ([]cliParsed, error) {
	if last != nil {
		switch last.opt.argType {
		case cliArgFlag:
			rest, err := p.goParseRest(leading, nil, trailing)
			return append([]cliParsed{{opt: last.opt, occ: cliOccurrence{invocation: last.inv}}}, rest...), err
		case cliArgSingle:
			if len(trailing) > 0 {
				rest, err := p.goParseRest(leading, nil, trailing[1:])
				return append([]cliParsed{{opt: last.opt, occ: cliOccurrence{invocation: last.inv, values: trailing[:1]}}}, rest...), err
			}
			return nil, &CLIError{Message: fmt.Sprintf("Bad arguments for option '%s': '' - you should provide exactly one argument", last.opt.name)}
		case cliArgList:
			if len(trailing) == 0 {
				return []cliParsed{{opt: last.opt, occ: cliOccurrence{invocation: last.inv}}}, nil
			}
		}
	}
	return p.parseRest(leading, last, trailing)
}

// parseRest mirrors Scallop.parseRest for the case with no positional options (Gobra declares none).
// A list option that ends the command line takes all trailing values when no leading argument precedes it. Otherwise
// TrailingArgumentsParser.parse, without trailing options, reports the leading arguments alone as excess if there are
// any, and the trailing arguments if there are none.
func (p *cliParser) parseRest(leading []string, last *cliLastOpt, trailing []string) ([]cliParsed, error) {
	if last == nil {
		if len(leading) > 0 {
			return nil, cliExcess(leading)
		}
		if len(trailing) > 0 {
			return nil, cliExcess(trailing)
		}
		return nil, nil
	}
	if len(leading) == 0 {
		return []cliParsed{{opt: last.opt, occ: cliOccurrence{invocation: last.inv, values: trailing}}}, nil
	}
	return nil, cliExcess(leading)
}

// ---- building the InputConfig (Scala ScallopGobraConfig.toInputConfig) --------------------------

func (p *cliParser) toInputConfig(parsed []cliParsed) (InputConfig, error) {
	byOpt := map[*cliOpt][]cliOccurrence{}
	for _, pr := range parsed {
		byOpt[pr.opt] = append(byOpt[pr.opt], pr.occ)
	}
	var ic InputConfig
	for _, o := range p.opts {
		occ := byOpt[o]
		if len(occ) == 0 || o.set == nil {
			// unsupplied options stay absent (toInputConfigOption); builtin switches have no InputConfig field
			continue
		}
		if err := o.set(&ic, o.name, occ); err != nil {
			return InputConfig{}, err
		}
	}
	for _, o := range p.opts {
		if occ := byOpt[o]; len(occ) > 0 && o.afterVerify != nil {
			o.afterVerify(&ic, o.name, occ)
		}
	}
	return ic, nil
}

// ---- help and version text ------------------------------------------------------------------------

func cliVersionText() string {
	build := CLIBuildVersion
	if build == "" {
		build = "(build metadata not injected)"
	}
	// The last line of the Scala literal has no margin, so stripMargin keeps its five spaces.
	return fmt.Sprintf("\n %s %s\n   version %s\n     ", cliGobraName, cliCopyright, build)
}

func cliBanner() string {
	return fmt.Sprintf(` %[1]s supports three modes for specifying input files that should be verified:
  %[1]s -i <input-files> [OPTIONS] OR
  %[1]s -p <directories> <optional project root> [OPTIONS] OR
  %[1]s -r <optional project root> <optional include and exclude package names> [OPTIONS]

 Mode 1 (-i):
  The first mode takes a list of files that must belong to the same package.
  Files belonging to the same package but missing in the list are not considered for type-checking and verification.
  Optionally, positional information can be provided for each file, e.g. <path to file>@42,111, such that only
  members at these positions will be verified.

 Mode 2 (-p):
  %[1]s verifies all `+"`.gobra` and `.go`"+` files in the provided directories,
  while treating files in the same directory as belonging to the same package.
  Verifies these packages. The project root (by default the current working directory) is used to derive a
  unique package identifier, since package names might not be unique.

 Mode 3 (-r):
  Transitively locates source files in subdirectories relative to the project root (by default the current
  working directory) and groups them to packages based on the relative path and package name.
  --includePackages <package names> and --excludePackages <package names> can be used to allow-
  or block-list packages.

 Note that --include <directories> is unrelated to the modes above and controls how %[1]s resolves
 package imports.

 Mode 4 (--config):
  Instructs %[1]s to read all configuration options from the provided JSON file. The only other permitted CLI option is '--printConfig'.

 Options:
`, cliGobraName)
}

// cliHelpInfo mirrors Scallop CliOptions.scala HelpInfo; default values are not appended to descriptions here.
type cliHelpInfo struct {
	argLine string
	descr   string
}

// helpShortNames mirrors Scallop.getOptionShortNames: the short name, unless it resolves to another option.
func (p *cliParser) helpShortNames(o *cliOpt) []string {
	if c := o.shortName(); c != 0 && p.byShort(c) == o {
		return []string{"-" + string(c)}
	}
	return nil
}

// helpInfo mirrors SimpleOption.helpInfo and ToggleOption.helpInfo.
func (p *cliParser) helpInfo(o *cliOpt) []cliHelpInfo {
	names := strings.Join(append(p.helpShortNames(o), "--"+o.name), ", ")
	if o.isToggle {
		return []cliHelpInfo{{argLine: names, descr: o.descrYes}, {argLine: "--no" + o.name, descr: o.descrNo}}
	}
	arg := ""
	switch o.argType {
	case cliArgSingle:
		arg = "<arg>"
	case cliArgList:
		arg = "<arg>..."
	}
	descr := o.descr
	if len(o.choices) > 0 {
		// ScallopHelpFormatter.getChoiceHelpText
		descr += " Choices: " + strings.Join(o.choices, ", ")
	}
	return []cliHelpInfo{{argLine: strings.TrimSpace(names + "  " + arg), descr: descr}}
}

// cliWrap mirrors Scallop Formatter.wrap.
func cliWrap(words []string, width int) []string {
	text := []string{""}
	for _, w := range words {
		last := len(text) - 1
		switch {
		case len(text[last])+1+len(w) <= width:
			text[last] += w + " "
		case len(text[last])+len(w) <= width:
			text[last] += w
		default:
			text = append(text, w+" ")
		}
	}
	return text
}

// cliOptionsHelp mirrors ScallopHelpFormatter.formatHelp for options without groups, subcommands or trailing arguments:
// options sorted by lower-cased name, then help and version, laid out by Formatter.format with the default width.
func cliOptionsHelp() string {
	const columnPadding, width, indent = 3, 80, 2
	p := newCLIParser()
	sorted := append([]*cliOpt(nil), p.opts...)
	sort.SliceStable(sorted, func(i, j int) bool {
		return strings.ToLower(sorted[i].name) < strings.ToLower(sorted[j].name)
	})
	var infos []cliHelpInfo
	for _, o := range append(sorted, cliHelpOpt, cliVersionOpt) {
		infos = append(infos, p.helpInfo(o)...)
	}
	argPadding := func(arg string) string {
		if strings.HasPrefix(arg, "--") {
			return "    "
		}
		return ""
	}
	argWidth := 0
	for _, h := range infos {
		argWidth = max(argWidth, len(argPadding(h.argLine)+h.argLine))
	}
	totalIndent := argWidth + columnPadding + indent
	var lines []string
	for _, h := range infos {
		argStr := strings.Repeat(" ", indent) + argPadding(h.argLine) + h.argLine
		for i, l := range cliWrap(strings.Split(h.descr, " "), width-totalIndent) {
			l = strings.Repeat(" ", totalIndent) + l
			if i == 0 {
				l = argStr + l[len(argStr):]
			}
			lines = append(lines, strings.TrimRight(l, " "))
		}
	}
	return strings.Join(lines, "\n")
}

// cliHelpText mirrors Scallop.printHelp: version, banner and option list, each printed with println.
func cliHelpText() string {
	return cliVersionText() + "\n" + cliBanner() + "\n" + cliOptionsHelp() + "\n"
}

// ---- argument files (Scallop ScallopArgListLoader.loadArgList and ArgumentTokenizer) ----------------

// cliLoadArgList returns args, or the tokens of the file or stdin that a first argument starting with '@' names.
func cliLoadArgList(args []string) ([]string, error) {
	if len(args) == 0 || !strings.HasPrefix(args[0], "@") {
		return args, nil
	}
	filename := args[0][1:]
	var data []byte
	var err error
	if args[0] == "@--" {
		filename = "<stdin>"
		data, err = io.ReadAll(os.Stdin)
		os.Stdin.Close()
	} else {
		data, err = os.ReadFile(filename)
	}
	if err != nil {
		// new FileInputStream throws, which is not a ScallopException.
		reason := err.Error()
		var errno syscall.Errno
		if errors.As(err, &errno) {
			reason = errno.Error()
			reason = strings.ToUpper(reason[:1]) + reason[1:]
		}
		panic(&CLIException{Class: "java.io.FileNotFoundException", Message: fmt.Sprintf("%s (%s)", filename, reason)})
	}
	tokens, expected := cliTokenize([]rune(string(data)))
	if expected != "" {
		return nil, &CLIError{Message: fmt.Sprintf("Unexpected end of file when reading options from %s, expected %s", filename, expected)}
	}
	return tokens, nil
}

// cliIsWhitespace mirrors java.lang.Character.isWhitespace.
func cliIsWhitespace(r rune) bool {
	switch {
	case r >= 0x09 && r <= 0x0D, r >= 0x1C && r <= 0x1F:
		return true
	case r == 0x00A0 || r == 0x2007 || r == 0x202F:
		return false
	default:
		return unicode.In(r, unicode.Zs, unicode.Zl, unicode.Zp)
	}
}

// cliTokenize mirrors ArgumentTokenizer.tokenize. expected is non-empty for its EOF result. The combinators' Failed
// result and unconsumed input cannot occur, since every character is whitespace or belongs to a token.
func cliTokenize(in []rune) (tokens []string, expected string) {
	i := 0
	for {
		for i < len(in) && cliIsWhitespace(in[i]) {
			i++
		}
		if i == len(in) {
			return tokens, ""
		}
		var b strings.Builder
		for i < len(in) && !cliIsWhitespace(in[i]) {
			switch in[i] {
			case '\'':
				// singleQuotedString: the content is taken as is
				i++
				for i < len(in) && in[i] != '\'' {
					b.WriteRune(in[i])
					i++
				}
				if i == len(in) {
					return nil, "'"
				}
				i++
			case '"':
				// doubleQuotedString: a backslash escapes only a backslash and a double quote
				i++
				for i < len(in) && in[i] != '"' {
					if in[i] == '\\' {
						if i+1 == len(in) {
							return nil, "escaped char"
						}
						if in[i+1] != '\\' && in[i+1] != '"' {
							b.WriteRune(in[i])
						}
						i++
					}
					b.WriteRune(in[i])
					i++
				}
				if i == len(in) {
					return nil, "\""
				}
				i++
			case '\\':
				// plainArgument: a backslash escapes any character
				if i+1 == len(in) {
					return nil, "escaped char"
				}
				b.WriteRune(in[i+1])
				i += 2
			default:
				b.WriteRune(in[i])
				i++
			}
		}
		tokens = append(tokens, b.String())
	}
}

// ---- entry point ----------------------------------------------------------------------------------

// ParseCLIArgs is the native equivalent of ScallopGobraConfig(args).toInputConfig.
//   - When the first argument is --help or -h, or --version or -v, it returns a CLIExit (Scallop verify behaviour).
//   - Otherwise it returns the parsed InputConfig, or a CLIError with the Scallop message.
//   - It panics with a *CLIException where Scala throws an exception that Scallop does not handle.
//
// Validation (InputConfig.validate) is not performed here; Config() performs it, as in Scala.
func ParseCLIArgs(args []string) (InputConfig, *CLIExit, error) {
	if len(args) > 0 && (args[0] == "--help" || args[0] == "-h") {
		return InputConfig{}, &CLIExit{Code: 0, Output: cliHelpText()}, nil
	}
	if len(args) > 0 && (args[0] == "--version" || args[0] == "-v") {
		return InputConfig{}, &CLIExit{Code: 0, Output: cliVersionText() + "\n"}, nil
	}
	loaded, err := cliLoadArgList(args)
	if err != nil {
		return InputConfig{}, nil, err
	}
	p := newCLIParser()
	parsed, err := p.parse(nil, loaded, nil)
	if err != nil {
		return InputConfig{}, nil, err
	}
	ic, err := p.toInputConfig(parsed)
	if err != nil {
		return InputConfig{}, nil, err
	}
	return ic, nil, nil
}
