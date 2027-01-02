// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Config.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
//
// Scope and inventory: ledger/gobra-mode-audit-01.md, validated against the pinned source. Every
// Scala Config / BaseConfig / InputConfig / RawConfig / mode-config definition in the file is translated
// here, including all validation rules and merge semantics.
//
// Translation notes:
//   - Scala Option[T] is *T for config values and InputConfigOption[T] (name + optional value) for
//     CLI/JSON inputs. Scala List/Vector are Go slices.
//   - Scala Violation(...) is util.Violation (panics), as in the source.
//   - Scala Either[Vector[VerifierError], X] is (X, ConfigErrors): a nil/empty error list is Right.
//   - Scala Config.packageInfoInputMap is a Map keyed by PackageInfo, whose equality is that of its id. Go
//     keys by *PackageInfo; the mode configs below insert one key per id. Go does not keep the insertion
//     order that Scala's maps of up to four entries have, so FormattedSummary lists packages by id.
//   - Scala setters that derived fields (cutInput, includeDirs, packageTimeoutDuration) are Go methods.
//   - The Scala ScallopGobraConfig CLI parser is translated natively in config_cli.go (ParseCLIArgs).
//     Scallop itself is not a dependency of the port.
//   - Scala Carbon backend is PROVISIONAL: values are recognized (see json_config.go), and no Carbon
//     implementation is substituted. Scala z3APIMode/Silicon checks are preserved exactly.
//   - Files and paths are strings. java.io.File and java.nio.file.Path operations are the helpers cliFile,
//     resolvePath, absolutePath and parentFile, which unlike path/filepath do not simplify "." and "..".
package frontend

import (
	"errors"
	"fmt"
	"log/slog"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode"

	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// ConfigErrors is the Left side of the Scala Either[Vector[VerifierError], _] results. A nil or empty
// slice means Right(...).
type ConfigErrors = JSONConfigErrors

// ---- defaults (ConfigDefaults / LoggerDefaults) ------------------------------------------------

// LogLevel mirrors ch.qos.logback.classic.Level. Ordering uses logback's integer levels.
type LogLevel struct {
	name  string
	value int32
}

var (
	LogLevelAll   = LogLevel{"ALL", math.MinInt32}
	LogLevelTrace = LogLevel{"TRACE", 5000}
	LogLevelDebug = LogLevel{"DEBUG", 10000}
	LogLevelInfo  = LogLevel{"INFO", 20000}
	LogLevelWarn  = LogLevel{"WARN", 30000}
	LogLevelError = LogLevel{"ERROR", 40000}
	LogLevelOff   = LogLevel{"OFF", math.MaxInt32}
)

// LogLevelByName mirrors Level.toLevel(arg) for the CLI choices ALL, TRACE, DEBUG, INFO, WARN, ERROR, OFF.
func LogLevelByName(s string) (LogLevel, bool) {
	for _, l := range []LogLevel{LogLevelAll, LogLevelTrace, LogLevelDebug, LogLevelInfo, LogLevelWarn, LogLevelError, LogLevelOff} {
		if l.name == s {
			return l, true
		}
	}
	return LogLevel{}, false
}

// Name returns the logback level name.
func (l LogLevel) Name() string { return l.name }

// ToInt mirrors Level.toInt.
func (l LogLevel) ToInt() int32 { return l.value }

// IsGreaterOrEqual mirrors Level.isGreaterOrEqual.
func (l LogLevel) IsGreaterOrEqual(other LogLevel) bool { return l.value >= other.value }

// DefaultLogLevel is LoggerDefaults.DefaultLevel.
var DefaultLogLevel = LogLevelInfo

// PackageTimeout mirrors scala.concurrent.duration.Duration. The zero value is zero nanoseconds.
type PackageTimeout struct {
	// Inf, MinusInf and Undefined are Duration's non-finite objects; at most one of them is set.
	// MinusInf also has the smallest D, so that waiting for it times out at once.
	Inf       bool
	MinusInf  bool
	Undefined bool
	D         time.Duration
	// text is toString of a FiniteDuration that was given with a unit, e.g. "60 seconds".
	text string
}

// DefaultPackageTimeout is Duration.Inf.
var DefaultPackageTimeout = PackageTimeout{Inf: true}

// Less mirrors Duration `<`: MinusInf < finite durations < Inf < Undefined.
func (p PackageTimeout) Less(other PackageTimeout) bool {
	rank := func(d PackageTimeout) int {
		switch {
		case d.MinusInf:
			return 0
		case d.Inf:
			return 2
		case d.Undefined:
			return 3
		default:
			return 1
		}
	}
	if left, right := rank(p), rank(other); left != 1 || right != 1 {
		return left < right
	}
	return p.D < other.D
}

// String mirrors Duration.toString.
func (p PackageTimeout) String() string {
	switch {
	case p.Inf:
		return "Duration.Inf"
	case p.MinusInf:
		return "Duration.MinusInf"
	case p.Undefined:
		return "Duration.Undefined"
	case p.text != "":
		return p.text
	}
	// Duration.fromNanos picks the coarsest unit that represents the duration exactly.
	for _, unit := range durationUnits {
		if p.D%unit.length == 0 {
			return unit.format(int64(p.D / unit.length))
		}
	}
	panic("unreachable: every duration is a multiple of a nanosecond")
}

// durationUnit is an entry of Duration.timeUnitLabels: the first label has no plural, the last one is
// used by toString.
type durationUnit struct {
	length time.Duration
	labels []string
}

var durationUnits = []durationUnit{
	{24 * time.Hour, []string{"d", "day"}},
	{time.Hour, []string{"h", "hr", "hour"}},
	{time.Minute, []string{"m", "min", "minute"}},
	{time.Second, []string{"s", "sec", "second"}},
	{time.Millisecond, []string{"ms", "milli", "millisecond"}},
	{time.Microsecond, []string{"µs", "micro", "microsecond"}},
	{time.Nanosecond, []string{"ns", "nano", "nanosecond"}},
}

func (u durationUnit) format(length int64) string {
	text := fmt.Sprintf("%d %s", length, u.labels[len(u.labels)-1])
	if length != 1 {
		text += "s"
	}
	return text
}

func durationUnitOf(name string) (durationUnit, bool) {
	for _, unit := range durationUnits {
		for i, label := range unit.labels {
			if name == label || i > 0 && name == label+"s" {
				return unit, true
			}
		}
	}
	return durationUnit{}, false
}

// javaDecimalDigits maps the decimal digits accepted by Java 21 Character.digit
// (Char, radix 10) to ASCII for the native signed integer converter. The BMP Nd
// ranges come from the pinned OpenJDK 21 UnicodeData; supplementary digits are
// deliberately not mapped, since Java's integer parsers inspect UTF-16 chars.
// Other characters (including signs) are left for ParseInt to validate.
func javaDecimalDigits(s string) string {
	return strings.Map(func(c rune) rune {
		if c <= 0x7f {
			return c
		}
		for _, zero := range [...]rune{
			0x0660, 0x06f0, 0x07c0, 0x0966, 0x09e6, 0x0a66,
			0x0ae6, 0x0b66, 0x0be6, 0x0c66, 0x0ce6, 0x0d66,
			0x0de6, 0x0e50, 0x0ed0, 0x0f20, 0x1040, 0x1090,
			0x17e0, 0x1810, 0x1946, 0x19d0, 0x1a80, 0x1a90,
			0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0,
			0xa900, 0xa9d0, 0xa9f0, 0xaa50, 0xabf0, 0xff10,
		} {
			if c >= zero && c <= zero+9 {
				return '0' + c - zero
			}
		}
		return c
	}, s)
}

// ParsePackageTimeout is Duration.apply(String) of Scala 2.13.18. Errors carry the message of the
// NumberFormatException or IllegalArgumentException that Scala throws.
func ParsePackageTimeout(s string) (PackageTimeout, error) {
	stripped := strings.Map(func(c rune) rune {
		if cliIsWhitespace(c) {
			return -1
		}
		return c
	}, s)
	switch stripped {
	case "Inf", "PlusInf", "+Inf", "Duration.Inf":
		return PackageTimeout{Inf: true}, nil
	case "MinusInf", "-Inf", "Duration.MinusInf":
		return PackageTimeout{MinusInf: true, D: math.MinInt64}, nil
	case "Duration.Undefined":
		return PackageTimeout{Undefined: true}, nil
	}
	// Scala examines UTF-16 Char values, so a supplementary code point's
	// surrogate code units are not letters.
	value := strings.TrimRightFunc(stripped, func(c rune) bool {
		return c <= 0xffff && unicode.IsLetter(c)
	})
	unit, ok := durationUnitOf(stripped[len(value):])
	if !ok {
		return PackageTimeout{}, errors.New("format error " + s)
	}
	if length, err := strconv.ParseInt(javaDecimalDigits(value), 10, 64); err == nil {
		if limit := math.MaxInt64 / int64(unit.length); length < -limit || length > limit {
			return PackageTimeout{}, errors.New("requirement failed: Duration is limited to +-(2^63-1)ns (ca. 292 years)")
		}
		return PackageTimeout{D: time.Duration(length) * unit.length, text: unit.format(length)}, nil
	}
	// java.lang.Double.parseDouble has no digit separators, unlike strconv.ParseFloat.
	length, err := strconv.ParseFloat(value, 64)
	if value == "" {
		return PackageTimeout{}, errors.New("empty String")
	}
	if strings.Contains(value, "_") || err != nil && !errors.Is(err, strconv.ErrRange) {
		return PackageTimeout{}, errors.New("For input string: \"" + value + "\"")
	}
	nanos := float64(unit.length) * length
	switch {
	case math.IsInf(nanos, 1):
		return PackageTimeout{Inf: true}, nil
	case math.IsInf(nanos, -1):
		return PackageTimeout{MinusInf: true, D: math.MinInt64}, nil
	case nanos > math.MaxInt64 || nanos < math.MinInt64:
		return PackageTimeout{}, errors.New("trying to construct too large duration with " + javaDoubleString(nanos) + "ns")
	}
	rounded := math.Floor(nanos) // Math.round rounds half up and saturates
	if nanos-rounded >= 0.5 {
		rounded++
	}
	switch {
	case rounded >= math.MaxInt64:
		return PackageTimeout{D: math.MaxInt64}, nil
	case rounded == math.MinInt64:
		return PackageTimeout{}, errors.New("requirement failed: Duration is limited to +-(2^63-1)ns (ca. 292 years)")
	default:
		return PackageTimeout{D: time.Duration(rounded)}, nil
	}
}

// MCE and MoreJoins defaults: see json_config.go for the types.
const (
	DefaultChoppingUpperBound            = 1
	DefaultTaskName                      = "gobra-task"
	DefaultModuleName                    = ""
	DefaultBackendValue                  = BackendSilicon
	DefaultParseOnly                     = false
	DefaultStopAfterEncoding             = false
	DefaultCheckOverflows                = false
	DefaultCheckConsistency              = false
	DefaultShouldChop                    = false
	DefaultInt32bit                      = false
	DefaultCacheParserAndTypeChecker     = false
	DefaultOnlyFilesWithHeader           = false
	DefaultAssumeInjectivityOnInhale     = true
	DefaultParallelizeBranches           = false
	DefaultConditionalizePermissions     = false
	DefaultZ3APIMode                     = false
	DefaultDisableNL                     = false
	DefaultHyperMode                     = false
	DefaultEnableExperimentalHyperFeatures = false
	DefaultNoVerify                      = false
	DefaultNoStreamErrors                = false
	DefaultRequireTriggers               = false
	DefaultDisableSetAxiomatization      = false
	DefaultUnsafeWildcardOptimization    = false
	DefaultEnableExperimentalFriendClauses = false
)

const (
	DefaultMCEMode   = MCEEnabled
	DefaultMoreJoins = MoreJoinsDisabled
)

// DefaultParseAndTypeCheckMode is TaskManagerMode.Parallel.
const DefaultParseAndTypeCheckMode = util.Parallel

// DefaultProjectRoot returns ConfigDefaults.DefaultProjectRoot: the absolute current working directory.
func DefaultProjectRoot() string {
	wd, err := os.Getwd()
	if err != nil {
		panic(err)
	}
	abs, err := filepath.Abs(wd)
	if err != nil {
		panic(err)
	}
	return abs
}

// DefaultGobraDirectory is None (not ".gobra") in the pinned source.
var DefaultGobraDirectory *string

// DefaultIncludePackages, DefaultExcludePackages, DefaultIncludeDirs, DefaultIsolate are empty lists.
var (
	DefaultIncludePackages []string
	DefaultExcludePackages []string
	DefaultIncludeDirs     []string
)

// GobraReporter is the Scala GobraReporter trait, which Config.scala imports from the reporting package.
type GobraReporter = reporting.GobraReporter

// ---- Config ------------------------------------------------------------------------------------

// IsolatePosition mirrors silver's SourcePosition(path, line, column) for --isolate positions.
// PROVISIONAL: silver ast SourcePosition is not yet ported to this package.
type IsolatePosition struct {
	Path   string
	Line   int
	Column int
}

// PackageInputMap maps packages to their input sources (Config.packageInfoInputMap).
type PackageInputMap map[*PackageInfo][]Source

// Config is the resolved Gobra configuration (Scala case class Config).
type Config struct {
	GobraDirectory *string
	// TaskName identifies a verification task (caching key, StatsCollector identity).
	TaskName string
    // Dormant scoped source request operand. Ordinary CLI/JSON Config
    // leaves this nil. Only the actual selected verification request
    // can carry its existing Stats task lifetime to later producers.
    scopedStatsLifetime *reporting.ScopedStatsTaskLifetime
    scopedGobraProducerReserve func()func()
	// PackageInfoInputMap contains a mapping of packages to all input sources for that package.
	PackageInfoInputMap PackageInputMap
    // Actual retained source map for source-produced configurations.
    // Ordinary/external pointer-map-only configurations have no source
    // iteration proof and must not be guessed by a selected suite.
    sourcePackageInputs *sourceConfigPackageMap
	ModuleName          string
	IncludeDirs         []string
	ProjectRoot         string
	Reporter            GobraReporter
	// AbortSignal cooperatively aborts a verification (Gobra-IDE).
	AbortSignal *util.AbortSignal
	// Backend is nil when no backend was specified; BackendOrDefault applies the default.
	Backend         *ViperBackend
	Isolate         *[]IsolatePosition
	ChoppingUpperBound int
	PackageTimeout  PackageTimeout
	Z3Exe           *string
	BoogieExe       *string
	LogLevel        LogLevel
	CacheFile       *string
	ShouldParse     bool
	ShouldTypeCheck bool
	ShouldDesugar   bool
	ShouldViperEncode bool
	CheckOverflows     bool
	CheckConsistency   bool
	ShouldVerify       bool
	ShouldChop         bool
	// Int32bit: 32-bit int/uint if true, else 64-bit (Go spec permits either).
	Int32bit                  bool
	CacheParserAndTypeChecker bool
	OnlyFilesWithHeader       bool
	AssumeInjectivityOnInhale bool
	ParallelizeBranches       bool
	ConditionalizePermissions bool
	Z3APIMode                 bool
	DisableNL                 bool
	MceMode                   MCEMode
	HyperMode                 bool
	EnableExperimentalHyperFeatures bool
	NoStreamErrors            bool
	ParseAndTypeCheckMode     util.TaskManagerMode
	RequireTriggers           bool
	DisableSetAxiomatization  bool
	UnsafeWildcardOptimization bool
	MoreJoins                 MoreJoinsMode
	EnableExperimentalFriendClauses bool
	AssertTimeout             *int
}

// WithScopedStatsTaskLifetime returns a Config copy carrying the actual
// request's existing token. Never mutate a shared Config or replace
// another request's identity. Reporter/taskName remain source values.
func (c Config) WithScopedStatsTaskLifetime(lifetime *reporting.ScopedStatsTaskLifetime) Config {
    if lifetime==nil||!lifetime.MatchesReporter(c.Reporter,c.TaskName)||
        (c.scopedStatsLifetime!=nil&&c.scopedStatsLifetime!=lifetime) {
        util.Violation("scoped Config requires the same source Stats task lifetime")
    }
    c.scopedStatsLifetime=lifetime
    return c
}

func (c Config) ScopedStatsTaskLifetime() *reporting.ScopedStatsTaskLifetime {
    if lifetime:=c.scopedStatsLifetime;lifetime!=nil {
        if !lifetime.MatchesReporter(c.Reporter,c.TaskName){
            util.Violation("scoped Config reporter/task identity changed")
        }
    }
    return c.scopedStatsLifetime
}

// The actual outer owner supplies its already selected producer tree
// with this exact same source Stats token. No callback is invoked by
// configuring the copy. Ordinary Config still carries neither operand.
func (c Config) WithScopedGobraProducerJoin(lifetime *reporting.ScopedStatsTaskLifetime,reserve func()func()) Config {
    if lifetime==nil||reserve==nil||c.ScopedStatsTaskLifetime()!=lifetime||
        c.scopedGobraProducerReserve!=nil{
        util.Violation("scoped Config requires its one actual Gobra producer tree")
    }
    c.scopedGobraProducerReserve=reserve
    return c
}
func (c Config) ScopedGobraProducerJoin() func()func() {
    lifetime:=c.ScopedStatsTaskLifetime()
    if (c.scopedGobraProducerReserve==nil)!=(lifetime==nil){
        util.Violation("scoped Gobra producer tree and source task lifetime must be bound together")
    }
    return c.scopedGobraProducerReserve
}

// Header is the "// +gobra" file header regex (Config.header). Java \s is
// [ \t\n\x0B\f\r]; Go's \s excludes VT, so the class is spelled out.
var Header = regexp.MustCompile(`//[ \t\n\x0B\f\r]*\+gobra`)

// PrettyPrintedHeader is Config.prettyPrintedHeader.
const PrettyPrintedHeader = "// +gobra"

// HyperModeOptionName and EnableExperimentalHyperFeaturesOptionName are the CLI/JSON option names.
const (
	HyperModeOptionName                         = "hyperMode"
	EnableExperimentalHyperFeaturesOptionName   = "enableExperimentalHyperFeatures"
)

// disallowedInOther mirrors Config.disallowedInOther.
var disallowedInOther = map[string]bool{
	"--input": true, "-i": true, "--directory": true, "-p": true,
	"--include": true, "-I": true, "--projectRoot": true,
}

// ValidateOtherArgs mirrors Config.validateOtherArgs.
func ValidateOtherArgs(args []string) ConfigErrors {
	var found []string
	for _, a := range args {
		if disallowedInOther[a] {
			found = append(found, a)
		}
	}
	if len(found) > 0 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
			"The 'other' field in the JSON config must not contain %s. "+
				"Use the dedicated JSON fields (input_files, pkg_path) instead.", strings.Join(found, ", ")))}
	}
	return nil
}

// BackendOrDefault mirrors Config.backendOrDefault.
func (c Config) BackendOrDefault() ViperBackend {
	if c.Backend != nil {
		return *c.Backend
	}
	return DefaultBackendValue
}

// TypeBounds mirrors the lazy val typeBounds: 64-bit Int/UInt unless Int32bit.
func (c Config) TypeBounds() util.TypeBounds {
	tb := util.NewTypeBounds()
	if !c.Int32bit {
		tb.Int = util.IntWith64Bit
		tb.UInt = util.UIntWith64Bit
	}
	return tb
}

// ApplyInputConfig mirrors Config.applyInputConfig. This Config takes precedence; InputConfig values
// are fallbacks, with the Scala per-field merge rules (boolean OR, minimum, must-match backend).
func (c Config) ApplyInputConfig(input InputConfig) Config {
	out := c
	if out.GobraDirectory == nil {
		out.GobraDirectory = input.GobraDirectory.Value
	}
	if input.IncludeDirs().Value != nil {
		out.IncludeDirs = distinctStrings(append(append([]string{}, c.IncludeDirs...), *input.IncludeDirs().Value...))
	}
	switch {
	case c.Backend == nil && input.Backend.Value == nil:
	case c.Backend == nil:
		b := *input.Backend.Value
		out.Backend = &b
	case input.Backend.Value == nil:
	case *c.Backend == *input.Backend.Value:
	default:
		util.Violation(fmt.Sprintf("Unable to merge differing backends from in-file configuration options, got %s and %s",
			*c.Backend, *input.Backend.Value))
	}
	if input.PackageTimeout.Value != nil {
		if out.PackageTimeout.Less(*input.PackageTimeout.Value) {
			// keep this config's value
		} else {
			out.PackageTimeout = *input.PackageTimeout.Value
		}
	}
	if out.Z3Exe == nil {
		out.Z3Exe = input.Z3Exe.Value
	}
	if out.BoogieExe == nil {
		out.BoogieExe = input.BoogieExe.Value
	}
	if input.LogLevel.Value != nil {
		if out.LogLevel.IsGreaterOrEqual(*input.LogLevel.Value) {
			out.LogLevel = *input.LogLevel.Value
		}
	}
	if out.CacheFile == nil {
		out.CacheFile = input.CacheFile.Value
	}
	out.CheckOverflows = c.CheckOverflows || isTrue(input.CheckOverflows)
	out.Int32bit = c.Int32bit || isTrue(input.Int32bit)
	out.CheckConsistency = c.CheckConsistency || isTrue(input.CheckConsistency)
	out.CacheParserAndTypeChecker = c.CacheParserAndTypeChecker
	out.OnlyFilesWithHeader = c.OnlyFilesWithHeader || isTrue(input.OnlyFilesWithHeader)
	out.AssumeInjectivityOnInhale = c.AssumeInjectivityOnInhale || isTrue(input.AssumeInjectivityOnInhale)
	out.ParallelizeBranches = c.ParallelizeBranches || isTrue(input.ParallelizeBranches)
	out.ConditionalizePermissions = c.ConditionalizePermissions || isTrue(input.ConditionalizePermissions)
	out.Z3APIMode = c.Z3APIMode || isTrue(input.Z3APIMode)
	out.DisableNL = c.DisableNL || isTrue(input.DisableNL)
	out.HyperMode = c.HyperMode || isTrue(input.HyperMode)
	out.EnableExperimentalHyperFeatures = c.EnableExperimentalHyperFeatures || isTrue(input.EnableExperimentalHyperFeatures)
	out.ShouldVerify = c.ShouldVerify && !isTrue(input.NoVerify)
	out.NoStreamErrors = c.NoStreamErrors || isTrue(input.NoStreamErrors)
	out.RequireTriggers = c.RequireTriggers || isTrue(input.RequireTriggers)
	out.DisableSetAxiomatization = c.DisableSetAxiomatization || isTrue(input.DisableSetAxiomatization)
	out.UnsafeWildcardOptimization = c.UnsafeWildcardOptimization || isTrue(input.UnsafeWildcardOptimization)
	if input.MoreJoins.Value != nil {
		out.MoreJoins = MergeMoreJoins(c.MoreJoins, *input.MoreJoins.Value)
	}
	out.EnableExperimentalFriendClauses = c.EnableExperimentalFriendClauses || isTrue(input.EnableExperimentalFriendClauses)
	switch {
	case c.AssertTimeout != nil && input.AssertTimeout.Value != nil:
		m := min(*c.AssertTimeout, *input.AssertTimeout.Value)
		out.AssertTimeout = &m
	case c.AssertTimeout != nil:
	default:
		out.AssertTimeout = input.AssertTimeout.Value
	}
	return out
}

// FormattedSummary mirrors Config.formatted: the human-readable resolved configuration for --printConfig.
func (c Config) FormattedSummary() string {
	type entry struct{ k, v string }
	orNone := func(p *string, none string) string {
		if p == nil {
			return none
		}
		return *p
	}
	includeDirs := "(none)"
	if len(c.IncludeDirs) > 0 {
		includeDirs = strings.Join(c.IncludeDirs, ", ")
	}
	entries := []entry{
		{"moduleName", c.ModuleName},
		{"projectRoot", c.ProjectRoot},
		{"includeDirs", includeDirs},
		{"backend", string(c.BackendOrDefault())},
		{"choppingUpperBound", strconv.Itoa(c.ChoppingUpperBound)},
		{"packageTimeout", c.PackageTimeout.String()},
		{"z3Exe", orNone(c.Z3Exe, "(default)")},
		{"boogieExe", orNone(c.BoogieExe, "(default)")},
		{"logLevel", c.LogLevel.Name()},
		{"cacheFile", orNone(c.CacheFile, "(none)")},
		{"checkOverflows", strconv.FormatBool(c.CheckOverflows)},
		{"checkConsistency", strconv.FormatBool(c.CheckConsistency)},
		{"int32bit", strconv.FormatBool(c.Int32bit)},
		{"onlyFilesWithHeader", strconv.FormatBool(c.OnlyFilesWithHeader)},
		{"gobraDirectory", orNone(c.GobraDirectory, "(none)")},
		{"assumeInjectivityOnInhale", strconv.FormatBool(c.AssumeInjectivityOnInhale)},
		{"parallelizeBranches", strconv.FormatBool(c.ParallelizeBranches)},
		{"conditionalizePermissions", strconv.FormatBool(c.ConditionalizePermissions)},
		{"z3APIMode", strconv.FormatBool(c.Z3APIMode)},
		{"disableNL", strconv.FormatBool(c.DisableNL)},
		{"mceMode", string(c.MceMode)},
		{"hyperMode", strconv.FormatBool(c.HyperMode)},
		{"enableExperimentalHyperFeatures", strconv.FormatBool(c.EnableExperimentalHyperFeatures)},
		{"requireTriggers", strconv.FormatBool(c.RequireTriggers)},
		{"moreJoins", string(c.MoreJoins)},
		{"disableSetAxiomatization", strconv.FormatBool(c.DisableSetAxiomatization)},
		{"unsafeWildcardOptimization", strconv.FormatBool(c.UnsafeWildcardOptimization)},
		{"enableExperimentalFriendClauses", strconv.FormatBool(c.EnableExperimentalFriendClauses)},
		{"assertTimeout", func() string {
			if c.AssertTimeout == nil {
				return "(none)"
			}
			return strconv.Itoa(*c.AssertTimeout)
		}()},
		{"noStreamErrors", strconv.FormatBool(c.NoStreamErrors)},
		{"parseAndTypeCheckMode", parseAndTypeCheckModeName(c.ParseAndTypeCheckMode)},
	}
	maxKeyLen := 0
	for _, e := range entries {
		maxKeyLen = max(maxKeyLen, len(e.k))
	}
	lines := []string{"Gobra Configuration:"}
	for _, e := range entries {
		lines = append(lines, fmt.Sprintf("  %-*s  %s", maxKeyLen, e.k, e.v))
	}
	lines = append(lines, "  packages:")
	if len(c.PackageInfoInputMap) == 0 {
		lines = append(lines, "  (none)")
	} else {
		pkgs := make([]*PackageInfo, 0, len(c.PackageInfoInputMap))
		for pkg := range c.PackageInfoInputMap {
			pkgs = append(pkgs, pkg)
		}
		sort.Slice(pkgs, func(i, j int) bool { return pkgs[i].ID() < pkgs[j].ID() })
		for _, pkg := range pkgs {
			srcs := c.PackageInfoInputMap[pkg]
			names := make([]string, 0, len(srcs))
			for _, s := range srcs {
				names = append(names, s.Name())
			}
			lines = append(lines, fmt.Sprintf("  %s -> [%s]", pkg.ID(), strings.Join(names, ", ")))
		}
	}
	return strings.Join(lines, "\n")
}

func parseAndTypeCheckModeName(m util.TaskManagerMode) string {
	switch m {
	case util.Lazy:
		return "Lazy"
	case util.Sequential:
		return "Sequential"
	default:
		return "Parallel"
	}
}

// ---- BaseConfig --------------------------------------------------------------------------------

// BaseConfig holds options shared by the RawConfig modes (Scala case class BaseConfig).
type BaseConfig struct {
	GobraDirectory   *string
	ModuleName       string
	IncludeDirs      []string
	Reporter         GobraReporter
	Backend          *ViperBackend
	Isolate          []IsolateEntry
	ChoppingUpperBound int
	PackageTimeout   PackageTimeout
	Z3Exe            *string
	BoogieExe        *string
	LogLevel         LogLevel
	CacheFile        *string
	ShouldParseOnly  bool
	StopAfterEncoding bool
	CheckOverflows   bool
	CheckConsistency bool
	Int32bit         bool
	CacheParserAndTypeChecker bool
	OnlyFilesWithHeader bool
	AssumeInjectivityOnInhale bool
	ParallelizeBranches bool
	ConditionalizePermissions bool
	Z3APIMode        bool
	DisableNL        bool
	MceMode          MCEMode
	HyperMode        bool
	EnableExperimentalHyperFeatures bool
	NoVerify         bool
	NoStreamErrors   bool
	ParseAndTypeCheckMode util.TaskManagerMode
	RequireTriggers  bool
	DisableSetAxiomatization bool
	UnsafeWildcardOptimization bool
	MoreJoins        MoreJoinsMode
	EnableExperimentalFriendClauses bool
	AssertTimeout    *int
}

// IsolateEntry mirrors Scala (Path, List[Int]) in BaseConfig.isolate.
type IsolateEntry struct {
	Path    string
	LineNrs []int
}

// ShouldParse mirrors BaseConfig.shouldParse (always true).
func (b BaseConfig) ShouldParse() bool { return true }

// ShouldTypeCheck mirrors BaseConfig.shouldTypeCheck.
func (b BaseConfig) ShouldTypeCheck() bool { return !b.ShouldParseOnly }

// ShouldDesugar mirrors BaseConfig.shouldDesugar.
func (b BaseConfig) ShouldDesugar() bool { return b.ShouldTypeCheck() }

// ShouldViperEncode mirrors BaseConfig.shouldViperEncode.
func (b BaseConfig) ShouldViperEncode() bool { return b.ShouldDesugar() }

// ShouldVerify mirrors BaseConfig.shouldVerify.
func (b BaseConfig) ShouldVerify() bool {
	return b.ShouldViperEncode() && !b.StopAfterEncoding && !b.NoVerify
}

// ShouldChop mirrors BaseConfig.shouldChop.
func (b BaseConfig) ShouldChop() bool {
	return b.ChoppingUpperBound > 1 || b.Isolated() != nil
}

// Isolated mirrors BaseConfig.isolated: nil when there are no isolation positions.
func (b BaseConfig) Isolated() *[]IsolatePosition {
	var positions []IsolatePosition
	for _, e := range b.Isolate {
		for _, idx := range e.LineNrs {
			positions = append(positions, IsolatePosition{Path: e.Path, Line: idx, Column: 0})
		}
	}
	if len(positions) == 0 {
		return nil
	}
	return &positions
}

// ---- InputConfig -------------------------------------------------------------------------------

// InputConfigOption is Scala InputConfigOption[T]: a named option that is either absent or carries a value.
type InputConfigOption[T any] struct {
	Name  string
	Value *T
}

// SomeOption builds a present option.
func SomeOption[T any](name string, v T) InputConfigOption[T] {
	return InputConfigOption[T]{Name: name, Value: &v}
}

// NoOption builds an absent option.
func NoOption[T any](name string) InputConfigOption[T] {
	return InputConfigOption[T]{Name: name}
}

// OrElse returns this option if it has a value, otherwise other (InputConfigOption.orElse).
func (o InputConfigOption[T]) OrElse(other InputConfigOption[T]) InputConfigOption[T] {
	if o.Value != nil {
		return o
	}
	return other
}

// MapOption is InputConfigOption.map, keeping the name.
func MapOption[T, U any](o InputConfigOption[T], f func(T) U) InputConfigOption[U] {
	if o.Value == nil {
		return NoOption[U](o.Name)
	}
	return SomeOption(o.Name, f(*o.Value))
}

// isTrue mirrors `opt.value.contains(true)`.
func isTrue(o InputConfigOption[bool]) bool { return o.Value != nil && *o.Value }

// orDefault mirrors `opt.value.getOrElse(default)`.
func orDefault[T any](o InputConfigOption[T], d T) T {
	if o.Value != nil {
		return *o.Value
	}
	return d
}

// InputFileWithIdxs is the Scala (File, List[Int]) tuple of cutInputWithIdxs.
type InputFileWithIdxs struct {
	File    string
	LineNrs []int
}

// InputConfig is the user-provided configuration, every field optional (Scala case class InputConfig).
// Field order follows the CLI option definitions in ScallopGobraConfig.
type InputConfig struct {
	// Input mode fields
	Input             InputConfigOption[[]string]
	CutInputWithIdxs  InputConfigOption[[]InputFileWithIdxs]
	Directory         InputConfigOption[[]string]
	Recursive         InputConfigOption[bool]
	ConfigFile        InputConfigOption[string]
	PrintConfig       InputConfigOption[bool]
	ProjectRoot       InputConfigOption[string]
	InclPackages      InputConfigOption[[]string]
	ExclPackages      InputConfigOption[[]string]
	// Configuration options
	GobraDirectory    InputConfigOption[string]
	ModuleName        InputConfigOption[string]
	Include           InputConfigOption[[]string]
	Backend           InputConfigOption[ViperBackend]
	Debug             InputConfigOption[bool]
	LogLevel          InputConfigOption[LogLevel]
	EraseGhost        InputConfigOption[bool]
	Goify             InputConfigOption[bool]
	Unparse           InputConfigOption[bool]
	PrintInternal     InputConfigOption[bool]
	PrintVpr          InputConfigOption[bool]
	ParseOnly         InputConfigOption[bool]
	ChoppingUpperBound InputConfigOption[int]
	PackageTimeout    InputConfigOption[PackageTimeout]
	Z3Exe             InputConfigOption[string]
	BoogieExe         InputConfigOption[string]
	CheckOverflows    InputConfigOption[bool]
	CacheFile         InputConfigOption[string]
	Int32bit          InputConfigOption[bool]
	OnlyFilesWithHeader InputConfigOption[bool]
	CheckConsistency  InputConfigOption[bool]
	AssumeInjectivityOnInhale InputConfigOption[bool]
	ParallelizeBranches InputConfigOption[bool]
	ConditionalizePermissions InputConfigOption[bool]
	Z3APIMode         InputConfigOption[bool]
	DisableNL         InputConfigOption[bool]
	UnsafeWildcardOptimization InputConfigOption[bool]
	MoreJoins         InputConfigOption[MoreJoinsMode]
	MceMode           InputConfigOption[MCEMode]
	HyperMode         InputConfigOption[bool]
	EnableExperimentalHyperFeatures InputConfigOption[bool]
	RequireTriggers   InputConfigOption[bool]
	NoVerify          InputConfigOption[bool]
	NoStreamErrors    InputConfigOption[bool]
	ParseAndTypeCheckMode InputConfigOption[util.TaskManagerMode]
	DisableSetAxiomatization InputConfigOption[bool]
	EnableExperimentalFriendClauses InputConfigOption[bool]
	AssertTimeout     InputConfigOption[int]
}

// CutInput mirrors the derived field cutInputWithIdxs.map(_.map(_._1)).
func (c InputConfig) CutInput() InputConfigOption[[]string] {
	return MapOption(c.CutInputWithIdxs, func(xs []InputFileWithIdxs) []string {
		out := make([]string, 0, len(xs))
		for _, x := range xs {
			out = append(out, x.File)
		}
		return out
	})
}

// IncludeDirs mirrors the derived field include.map(_.map(_.toPath).toVector). Paths are kept as strings.
func (c InputConfig) IncludeDirs() InputConfigOption[[]string] {
	return c.Include
}

// PackageTimeoutDuration mirrors the derived field packageTimeoutDuration (same value as packageTimeout).
func (c InputConfig) PackageTimeoutDuration() InputConfigOption[PackageTimeout] {
	return c.PackageTimeout
}

// allOptionNames lists every InputConfigOption field in declaration order. Scala validation reflects
// over getDeclaredFields; the derived fields there (cutInput, includeDirs, packageTimeoutDuration) hold
// the same presence as their base fields, so they are represented by the base options only.
func (c InputConfig) allOptions() []interface{ optionName() string; isDefined() bool } {
	return []interface{ optionName() string; isDefined() bool }{
		c.Input.asAny(), c.CutInputWithIdxs.asAny(), c.Directory.asAny(), c.Recursive.asAny(), c.ConfigFile.asAny(),
		c.PrintConfig.asAny(), c.ProjectRoot.asAny(), c.InclPackages.asAny(), c.ExclPackages.asAny(),
		c.GobraDirectory.asAny(), c.ModuleName.asAny(), c.Include.asAny(), c.Backend.asAny(), c.Debug.asAny(),
		c.LogLevel.asAny(), c.EraseGhost.asAny(), c.Goify.asAny(), c.Unparse.asAny(), c.PrintInternal.asAny(),
		c.PrintVpr.asAny(), c.ParseOnly.asAny(), c.ChoppingUpperBound.asAny(), c.PackageTimeout.asAny(),
		c.Z3Exe.asAny(), c.BoogieExe.asAny(), c.CheckOverflows.asAny(), c.CacheFile.asAny(), c.Int32bit.asAny(),
		c.OnlyFilesWithHeader.asAny(), c.CheckConsistency.asAny(), c.AssumeInjectivityOnInhale.asAny(),
		c.ParallelizeBranches.asAny(), c.ConditionalizePermissions.asAny(), c.Z3APIMode.asAny(), c.DisableNL.asAny(),
		c.UnsafeWildcardOptimization.asAny(), c.MoreJoins.asAny(), c.MceMode.asAny(), c.HyperMode.asAny(),
		c.EnableExperimentalHyperFeatures.asAny(), c.RequireTriggers.asAny(), c.NoVerify.asAny(),
		c.NoStreamErrors.asAny(), c.ParseAndTypeCheckMode.asAny(), c.DisableSetAxiomatization.asAny(),
		c.EnableExperimentalFriendClauses.asAny(), c.AssertTimeout.asAny(),
	}
}

// anyOption is the type-erased view used by validation (conflicts / mutual exclusion).
type anyOption struct {
	name    string
	defined bool
}

func (a anyOption) optionName() string { return a.name }
func (a anyOption) isDefined() bool    { return a.defined }

func (o InputConfigOption[T]) asAny() anyOptionView {
	return anyOption{name: o.Name, defined: o.Value != nil}
}

type anyOptionView = interface {
	optionName() string
	isDefined() bool
}

// OrElse combines this config with other, giving precedence to this config's values (InputConfig.orElse).
func (c InputConfig) OrElse(other InputConfig) InputConfig {
	return InputConfig{
		Input: c.Input.OrElse(other.Input), CutInputWithIdxs: c.CutInputWithIdxs.OrElse(other.CutInputWithIdxs),
		Directory: c.Directory.OrElse(other.Directory), Recursive: c.Recursive.OrElse(other.Recursive),
		ConfigFile: c.ConfigFile.OrElse(other.ConfigFile), PrintConfig: c.PrintConfig.OrElse(other.PrintConfig),
		ProjectRoot: c.ProjectRoot.OrElse(other.ProjectRoot), InclPackages: c.InclPackages.OrElse(other.InclPackages),
		ExclPackages: c.ExclPackages.OrElse(other.ExclPackages), GobraDirectory: c.GobraDirectory.OrElse(other.GobraDirectory),
		ModuleName: c.ModuleName.OrElse(other.ModuleName), Include: c.Include.OrElse(other.Include),
		Backend: c.Backend.OrElse(other.Backend), Debug: c.Debug.OrElse(other.Debug), LogLevel: c.LogLevel.OrElse(other.LogLevel),
		EraseGhost: c.EraseGhost.OrElse(other.EraseGhost), Goify: c.Goify.OrElse(other.Goify),
		Unparse: c.Unparse.OrElse(other.Unparse), PrintInternal: c.PrintInternal.OrElse(other.PrintInternal),
		PrintVpr: c.PrintVpr.OrElse(other.PrintVpr), ParseOnly: c.ParseOnly.OrElse(other.ParseOnly),
		ChoppingUpperBound: c.ChoppingUpperBound.OrElse(other.ChoppingUpperBound),
		PackageTimeout: c.PackageTimeout.OrElse(other.PackageTimeout), Z3Exe: c.Z3Exe.OrElse(other.Z3Exe),
		BoogieExe: c.BoogieExe.OrElse(other.BoogieExe), CheckOverflows: c.CheckOverflows.OrElse(other.CheckOverflows),
		CacheFile: c.CacheFile.OrElse(other.CacheFile), Int32bit: c.Int32bit.OrElse(other.Int32bit),
		OnlyFilesWithHeader: c.OnlyFilesWithHeader.OrElse(other.OnlyFilesWithHeader),
		CheckConsistency: c.CheckConsistency.OrElse(other.CheckConsistency),
		AssumeInjectivityOnInhale: c.AssumeInjectivityOnInhale.OrElse(other.AssumeInjectivityOnInhale),
		ParallelizeBranches: c.ParallelizeBranches.OrElse(other.ParallelizeBranches),
		ConditionalizePermissions: c.ConditionalizePermissions.OrElse(other.ConditionalizePermissions),
		Z3APIMode: c.Z3APIMode.OrElse(other.Z3APIMode), DisableNL: c.DisableNL.OrElse(other.DisableNL),
		UnsafeWildcardOptimization: c.UnsafeWildcardOptimization.OrElse(other.UnsafeWildcardOptimization),
		MoreJoins: c.MoreJoins.OrElse(other.MoreJoins), MceMode: c.MceMode.OrElse(other.MceMode),
		HyperMode: c.HyperMode.OrElse(other.HyperMode),
		EnableExperimentalHyperFeatures: c.EnableExperimentalHyperFeatures.OrElse(other.EnableExperimentalHyperFeatures),
		RequireTriggers: c.RequireTriggers.OrElse(other.RequireTriggers), NoVerify: c.NoVerify.OrElse(other.NoVerify),
		NoStreamErrors: c.NoStreamErrors.OrElse(other.NoStreamErrors),
		ParseAndTypeCheckMode: c.ParseAndTypeCheckMode.OrElse(other.ParseAndTypeCheckMode),
		DisableSetAxiomatization: c.DisableSetAxiomatization.OrElse(other.DisableSetAxiomatization),
		EnableExperimentalFriendClauses: c.EnableExperimentalFriendClauses.OrElse(other.EnableExperimentalFriendClauses),
		AssertTimeout: c.AssertTimeout.OrElse(other.AssertTimeout),
	}
}

// distinctStrings keeps first occurrences (Scala .distinct).
func distinctStrings(xs []string) []string {
	seen := map[string]bool{}
	var out []string
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	return out
}

// mergeListOption mirrors InputConfig.merge's mergeListOption: concatenate and deduplicate.
func mergeListOption(a, b InputConfigOption[[]string]) InputConfigOption[[]string] {
	switch {
	case a.Value != nil && b.Value != nil:
		return SomeOption(a.Name, distinctStrings(append(append([]string{}, *a.Value...), *b.Value...)))
	case a.Value != nil:
		return a
	default:
		return b
	}
}

// mergeMustMatch mirrors InputConfig.merge's mergeMustMatch: must match if both are defined.
func mergeMustMatch[A comparable](a, b InputConfigOption[A], fieldName string) InputConfigOption[A] {
	switch {
	case a.Value == nil:
		return b
	case b.Value == nil:
		return a
	case *a.Value == *b.Value:
		return a
	default:
		util.Violation(fmt.Sprintf("Unable to merge differing %s from configuration options, got %v and %v", fieldName, *a.Value, *b.Value))
		return a
	}
}

// mergeOr mirrors InputConfig.merge's mergeOr over booleans.
func mergeOr(a, b InputConfigOption[bool]) InputConfigOption[bool] {
	switch {
	case isTrue(a) || isTrue(b):
		return SomeOption(a.Name, true)
	case a.Value != nil && b.Value != nil:
		return SomeOption(a.Name, false)
	case a.Value != nil:
		return a
	default:
		return b
	}
}

// MergeMoreJoins mirrors MoreJoins.merge.
func MergeMoreJoins(m1, m2 MoreJoinsMode) MoreJoinsMode {
	switch {
	case m1 == MoreJoinsAll || m2 == MoreJoinsAll:
		return MoreJoinsAll
	case m1 == MoreJoinsImpure || m2 == MoreJoinsImpure:
		return MoreJoinsImpure
	default:
		return MoreJoinsDisabled
	}
}

// Merge mirrors InputConfig.merge: list concatenation, must-match backends, minimum timeouts and log
// levels, OR for boolean flags, and MoreJoins.merge.
func (c InputConfig) Merge(other InputConfig) InputConfig {
	minTimeout := func(a, b InputConfigOption[PackageTimeout]) InputConfigOption[PackageTimeout] {
		switch {
		case a.Value != nil && b.Value != nil:
			if a.Value.Less(*b.Value) {
				return SomeOption(a.Name, *a.Value)
			}
			return SomeOption(a.Name, *b.Value)
		case a.Value != nil:
			return a
		default:
			return b
		}
	}
	return InputConfig{
		Input: mergeListOption(c.Input, other.Input),
		CutInputWithIdxs: func() InputConfigOption[[]InputFileWithIdxs] {
			a, b := c.CutInputWithIdxs, other.CutInputWithIdxs
			switch {
			case a.Value != nil && b.Value != nil:
				return SomeOption(a.Name, distinctFileIdxs(append(append([]InputFileWithIdxs{}, *a.Value...), *b.Value...)))
			case a.Value != nil:
				return a
			default:
				return b
			}
		}(),
		Directory: mergeListOption(c.Directory, other.Directory),
		Recursive: c.Recursive.OrElse(other.Recursive),
		ConfigFile: c.ConfigFile.OrElse(other.ConfigFile),
		PrintConfig: c.PrintConfig.OrElse(other.PrintConfig),
		ProjectRoot: c.ProjectRoot.OrElse(other.ProjectRoot),
		InclPackages: mergeListOption(c.InclPackages, other.InclPackages),
		ExclPackages: mergeListOption(c.ExclPackages, other.ExclPackages),
		GobraDirectory: c.GobraDirectory.OrElse(other.GobraDirectory),
		ModuleName: c.ModuleName.OrElse(other.ModuleName),
		Include: mergeListOption(c.Include, other.Include),
		Backend: mergeMustMatchBackend(c.Backend, other.Backend),
		Debug: c.Debug.OrElse(other.Debug),
		LogLevel: func() InputConfigOption[LogLevel] {
			a, b := c.LogLevel, other.LogLevel
			switch {
			case a.Value != nil && b.Value != nil:
				if a.Value.IsGreaterOrEqual(*b.Value) {
					return SomeOption(a.Name, *b.Value)
				}
				return SomeOption(a.Name, *a.Value)
			case a.Value != nil:
				return a
			default:
				return b
			}
		}(),
		EraseGhost: c.EraseGhost.OrElse(other.EraseGhost), Goify: c.Goify.OrElse(other.Goify),
		Unparse: c.Unparse.OrElse(other.Unparse), PrintInternal: c.PrintInternal.OrElse(other.PrintInternal),
		PrintVpr: c.PrintVpr.OrElse(other.PrintVpr), ParseOnly: c.ParseOnly.OrElse(other.ParseOnly),
		ChoppingUpperBound: c.ChoppingUpperBound.OrElse(other.ChoppingUpperBound),
		PackageTimeout: minTimeout(c.PackageTimeout, other.PackageTimeout),
		Z3Exe: c.Z3Exe.OrElse(other.Z3Exe), BoogieExe: c.BoogieExe.OrElse(other.BoogieExe),
		CheckOverflows: c.CheckOverflows.OrElse(other.CheckOverflows), CacheFile: c.CacheFile.OrElse(other.CacheFile),
		Int32bit: c.Int32bit.OrElse(other.Int32bit), OnlyFilesWithHeader: c.OnlyFilesWithHeader.OrElse(other.OnlyFilesWithHeader),
		CheckConsistency: c.CheckConsistency.OrElse(other.CheckConsistency),
		AssumeInjectivityOnInhale: c.AssumeInjectivityOnInhale.OrElse(other.AssumeInjectivityOnInhale),
		ParallelizeBranches: c.ParallelizeBranches.OrElse(other.ParallelizeBranches),
		ConditionalizePermissions: c.ConditionalizePermissions.OrElse(other.ConditionalizePermissions),
		Z3APIMode: c.Z3APIMode.OrElse(other.Z3APIMode), DisableNL: c.DisableNL.OrElse(other.DisableNL),
		UnsafeWildcardOptimization: c.UnsafeWildcardOptimization.OrElse(other.UnsafeWildcardOptimization),
		MoreJoins: func() InputConfigOption[MoreJoinsMode] {
			a, b := c.MoreJoins, other.MoreJoins
			switch {
			case a.Value != nil && b.Value != nil:
				return SomeOption(a.Name, MergeMoreJoins(*a.Value, *b.Value))
			case a.Value != nil:
				return a
			default:
				return b
			}
		}(),
		MceMode: c.MceMode.OrElse(other.MceMode),
		HyperMode: mergeOr(c.HyperMode, other.HyperMode),
		EnableExperimentalHyperFeatures: c.EnableExperimentalHyperFeatures.OrElse(other.EnableExperimentalHyperFeatures),
		RequireTriggers: c.RequireTriggers.OrElse(other.RequireTriggers),
		NoVerify: mergeOr(c.NoVerify, other.NoVerify),
		NoStreamErrors: mergeOr(c.NoStreamErrors, other.NoStreamErrors),
		ParseAndTypeCheckMode: c.ParseAndTypeCheckMode.OrElse(other.ParseAndTypeCheckMode),
		DisableSetAxiomatization: c.DisableSetAxiomatization.OrElse(other.DisableSetAxiomatization),
		EnableExperimentalFriendClauses: mergeOr(c.EnableExperimentalFriendClauses, other.EnableExperimentalFriendClauses),
		AssertTimeout: func() InputConfigOption[int] {
			a, b := c.AssertTimeout, other.AssertTimeout
			switch {
			case a.Value != nil && b.Value != nil:
				return SomeOption(a.Name, min(*a.Value, *b.Value))
			case a.Value != nil:
				return a
			default:
				return b
			}
		}(),
	}
}

func mergeMustMatchBackend(a, b InputConfigOption[ViperBackend]) InputConfigOption[ViperBackend] {
	return mergeMustMatch(a, b, "backends")
}

// distinctFileIdxs keeps first occurrences of (file, line numbers) tuples.
func distinctFileIdxs(xs []InputFileWithIdxs) []InputFileWithIdxs {
	seen := map[string]bool{}
	var out []InputFileWithIdxs
	for _, x := range xs {
		key := fmt.Sprintf("%s\x00%v", x.File, x.LineNrs)
		if !seen[key] {
			seen[key] = true
			out = append(out, x)
		}
	}
	return out
}

// Validate mirrors InputConfig.validate. It evaluates every check (as the Scala argument list does) and
// accumulates the errors.
func (c InputConfig) Validate(isInputOptional, skipIncludeDirChecks bool) ConfigErrors {
	isSiliconBased := false
	switch orDefault(c.Backend, DefaultBackendValue) {
	case BackendSilicon, BackendViperServerSilicon:
		isSiliconBased = true
	}

	var modeCheck ConfigErrors
	if isInputOptional {
		modeCheck = mutuallyExclusive(c.Input.asAny(), c.Directory.asAny(), c.Recursive.asAny(), c.ConfigFile.asAny())
	} else {
		modeCheck = validateConditions(
			requireOne(c.Input.asAny(), c.Directory.asAny(), c.Recursive.asAny(), c.ConfigFile.asAny()),
			nonEmptyIfDefined(c.Input.Name, c.Input.Value != nil, lenOf(c.Input)),
			nonEmptyIfDefined(c.Directory.Name, c.Directory.Value != nil, lenOfDir(c.Directory)),
			nonFalseIfDefined(c.Recursive),
		)
	}

	errOf := func(cond bool, msg string) ConfigErrors {
		if cond {
			return ConfigErrors{reporting.NewConfigError(msg)}
		}
		return nil
	}

	allOpts := c.allOptions()
	var others []anyOptionView
	for _, o := range allOpts {
		if o.optionName() == c.ConfigFile.Name || o.optionName() == c.PrintConfig.Name {
			continue
		}
		others = append(others, o)
	}

	return validateConditions(
		modeCheck,
		conflicts(c.Input.asAny(), []anyOptionView{c.ProjectRoot.asAny(), c.InclPackages.asAny(), c.ExclPackages.asAny()}),
		conflicts(c.Directory.asAny(), []anyOptionView{c.InclPackages.asAny(), c.ExclPackages.asAny()}),
		conflicts(c.ConfigFile.asAny(), others),
		errOf(isTrue(c.ParallelizeBranches) && !isSiliconBased, "The selected backend does not support branch parallelization."),
		errOf(isTrue(c.ConditionalizePermissions) && !isSiliconBased, "The selected backend does not support --conditionalizePermissions."),
		errOf(isTrue(c.Z3APIMode) && !isSiliconBased, "The selected backend does not support --z3APIMode."),
		errOf(c.MceMode.Value != nil && !isSiliconBased, "The flag --mceMode can only be used with Silicon or ViperServer with Silicon."),
		errOf(c.UnsafeWildcardOptimization.Value != nil && !isSiliconBased, "The flag --unsafeWildcardOptimization can only be used with Silicon or ViperServer with Silicon."),
		errOf(c.MoreJoins.Value != nil && !isSiliconBased, "The flag --moreJoins can only be used with Silicon or ViperServer with Silicon."),
		errOf(isTrue(c.DisableSetAxiomatization) && !isSiliconBased, "The selected backend does not support --disableSetAxiomatization."),
		errOf(isTrue(c.DisableNL) && !isSiliconBased, "--disableNL can only be used with Silicon or ViperServer with Silicon."),
		errOf(c.AssertTimeout.Value != nil && !isSiliconBased, "The flag --assertTimeout can only be used with Silicon or ViperServer with Silicon."),
		func() ConfigErrors {
			if c.AssertTimeout.Value != nil && *c.AssertTimeout.Value <= 0 {
				return ConfigErrors{reporting.NewConfigError("--assertTimeout must be a positive integer (milliseconds).")}
			}
			return nil
		}(),
		errOf(isTrue(c.PrintConfig) && c.ConfigFile.Value == nil, "--printConfig requires --config."),
		validateFilesExist(c.CutInput()),
		validateFilesIsFile(c.CutInput()),
		validateFilesExist(c.Directory),
		validateFilesIsDirectory(c.Directory),
		validateFileExists(c.ConfigFile),
		validateFileExists(c.ProjectRoot),
		validateFileIsDirectory(c.ProjectRoot),
		skipOrCheck(skipIncludeDirChecks, func() ConfigErrors { return validateFilesExist(c.Include) }),
		skipOrCheck(skipIncludeDirChecks, func() ConfigErrors { return validateFilesIsDirectory(c.Include) }),
	)
}

func skipOrCheck(skip bool, check func() ConfigErrors) ConfigErrors {
	if skip {
		return nil
	}
	return check()
}

func lenOf(o InputConfigOption[[]string]) int {
	if o.Value == nil {
		return -1
	}
	return len(*o.Value)
}

func lenOfDir(o InputConfigOption[[]string]) int { return lenOf(o) }

// mutuallyExclusive: only one of the options may be defined.
func mutuallyExclusive(options ...anyOptionView) ConfigErrors {
	n := 0
	names := make([]string, 0, len(options))
	for _, o := range options {
		names = append(names, o.optionName())
		if o.isDefined() {
			n++
		}
	}
	if n > 1 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
			"There should be only one or zero of the following options: %s", strings.Join(names, ", ")))}
	}
	return nil
}

// requireOne: exactly one option must be defined.
func requireOne(options ...anyOptionView) ConfigErrors {
	n := 0
	names := make([]string, 0, len(options))
	for _, o := range options {
		names = append(names, o.optionName())
		if o.isDefined() {
			n++
		}
	}
	if n != 1 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
			"There should be exactly one of the following options: %s", strings.Join(names, ", ")))}
	}
	return nil
}

// nonEmptyIfDefined: a defined list option must have at least one element. n is the list length or -1 if absent.
func nonEmptyIfDefined(name string, defined bool, n int) ConfigErrors {
	if defined && n == 0 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
			"There should be at least one element for option '%s' but zero were provided", name))}
	}
	return nil
}

// nonFalseIfDefined: a defined boolean option must not be false.
func nonFalseIfDefined(opt InputConfigOption[bool]) ConfigErrors {
	if opt.Value != nil && !*opt.Value {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
			"Option '%s' cannot be set to false but must be omitted instead", opt.Name))}
	}
	return nil
}

// conflicts: if opt is defined, none of list may be defined.
func conflicts(opt anyOptionView, list []anyOptionView) ConfigErrors {
	var conflict anyOptionView
	for _, o := range list {
		if o.isDefined() {
			conflict = o
			break
		}
	}
	if conflict != nil && opt.isDefined() {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
			"Option '%s' conflicts with option '%s'", opt.optionName(), conflict.optionName()))}
	}
	return nil
}

func validateFileExists(opt InputConfigOption[string]) ConfigErrors {
	if opt.Value == nil {
		return nil
	}
	if _, err := os.Stat(*opt.Value); err != nil {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf("File '%s' not found.", *opt.Value))}
	}
	return nil
}

func validateFileIsDirectory(opt InputConfigOption[string]) ConfigErrors {
	if opt.Value == nil {
		return nil
	}
	info, err := os.Stat(*opt.Value)
	if err != nil || !info.IsDir() {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf("File '%s' is not a directory.", *opt.Value))}
	}
	return nil
}

func validateFilesExist(opt InputConfigOption[[]string]) ConfigErrors {
	if opt.Value == nil {
		return nil
	}
	var problems []string
	for _, f := range *opt.Value {
		if _, err := os.Stat(f); err != nil {
			problems = append(problems, f)
		}
	}
	if len(problems) > 0 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf("File(s) %s not found.", strings.Join(problems, ", ")))}
	}
	return nil
}

func validateFilesIsFile(opt InputConfigOption[[]string]) ConfigErrors {
	if opt.Value == nil {
		return nil
	}
	var problems []string
	for _, f := range *opt.Value {
		info, err := os.Stat(f)
		if err != nil || !info.Mode().IsRegular() {
			problems = append(problems, f)
		}
	}
	if len(problems) > 0 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf("File(s) %s is not a file.", strings.Join(problems, ", ")))}
	}
	return nil
}

func validateFilesIsDirectory(opt InputConfigOption[[]string]) ConfigErrors {
	if opt.Value == nil {
		return nil
	}
	var problems []string
	for _, f := range *opt.Value {
		info, err := os.Stat(f)
		if err != nil || !info.IsDir() {
			problems = append(problems, f)
		}
	}
	if len(problems) > 0 {
		return ConfigErrors{reporting.NewConfigError(fmt.Sprintf("File(s) %s is not a directory.", strings.Join(problems, ", ")))}
	}
	return nil
}

// validateConditions folds conditions as the Scala validateConditions: the first error list is kept and
// later error lists are appended to it.
func validateConditions(conds ...ConfigErrors) ConfigErrors {
	var acc ConfigErrors
	for _, c := range conds {
		if len(c) == 0 {
			continue
		}
		acc = append(acc, c...)
	}
	return acc
}

// Config constructs a resolved Config from this InputConfig. It validates first, then builds the RawConfig.
func (c InputConfig) Config(isInputOptional, skipIncludeDirChecks bool) (Config, ConfigErrors) {
    return c.configWithScopedExit(isInputOptional,skipIncludeDirChecks,nil)
}
func (c InputConfig) ConfigForScopedCLI(isInputOptional,skipIncludeDirChecks bool,owner *ScopedCLIExitOwner)(Config,ConfigErrors){
    if owner==nil{util.Violation("scoped CLI Config requires its actual exit owner")}
    return c.configWithScopedExit(isInputOptional,skipIncludeDirChecks,owner)
}
func (c InputConfig) configWithScopedExit(isInputOptional,skipIncludeDirChecks bool,owner *ScopedCLIExitOwner)(Config,ConfigErrors){
	if errs := c.Validate(isInputOptional, skipIncludeDirChecks); len(errs) > 0 {
		return Config{}, errs
	}
	raw := c.rawConfig(isInputOptional)
    if owner!=nil{
        if file,ok:=raw.(ConfigFileModeConfig);ok{return file.configWithScopedExit(owner)}
    }
	return raw.Config()
}

func (c InputConfig) rawConfig(isInputOptional bool) RawConfig {
	cutInputs := c.CutInputWithIdxs.Value
	dirs := c.Directory.Value
	recursive := isTrue(c.Recursive)
	switch {
	case c.ConfigFile.Value != nil:
		return ConfigFileModeConfig{ConfigFile: *c.ConfigFile.Value}
	case cutInputs != nil && dirs == nil && !recursive:
		return c.fileModeConfig(*cutInputs)
	case cutInputs == nil && dirs != nil && !recursive:
		return c.packageModeConfig(*dirs)
	case cutInputs == nil && dirs == nil && recursive:
		return c.recursiveModeConfig()
	case cutInputs == nil && dirs == nil && !recursive:
		if !isInputOptional {
			util.Violation("the configuration mode should be one of file, package, recursive or config unless inputs are optional")
		}
		return c.noInputModeConfig()
	default:
		util.Violation("multiple modes have been found, which should have been caught by input validation")
		return nil
	}
}

func (c InputConfig) fileModeConfig(cutInputs []InputFileWithIdxs) FileModeConfig {
	var files []string
	var isolate []IsolateEntry
	for _, x := range cutInputs {
		files = append(files, x.File)
		isolate = append(isolate, IsolateEntry{Path: x.File, LineNrs: x.LineNrs})
	}
	return FileModeConfig{InputFiles: files, BaseConfig: c.baseConfig(isolate)}
}

func (c InputConfig) packageModeConfig(dirs []string) PackageModeConfig {
	return PackageModeConfig{
		InputDirectories: dirs,
		ProjectRoot:      orDefault(c.ProjectRoot, DefaultProjectRoot()),
		BaseConfig:       c.baseConfig(nil),
	}
}

func (c InputConfig) recursiveModeConfig() RecursiveModeConfig {
	return RecursiveModeConfig{
		ProjectRoot:     orDefault(c.ProjectRoot, DefaultProjectRoot()),
		IncludePackages: orDefault(c.InclPackages, DefaultIncludePackages),
		ExcludePackages: orDefault(c.ExclPackages, DefaultExcludePackages),
		BaseConfig:      c.baseConfig(nil),
	}
}

func (c InputConfig) noInputModeConfig() NoInputModeConfig {
	return NoInputModeConfig{BaseConfig: c.baseConfig(nil)}
}

func (c InputConfig) baseConfig(isolate []IsolateEntry) BaseConfig {
	return BaseConfig{
		GobraDirectory: c.GobraDirectory.Value,
		ModuleName:     orDefault(c.ModuleName, DefaultModuleName),
		IncludeDirs:    orDefault(c.Include, DefaultIncludeDirs),
		Reporter: reporting.FileWriterReporter{
			ReporterName: reporting.NewFileWriterReporter().ReporterName,
			Unparse:     orDefault(c.Unparse, false),
			EraseGhost:  orDefault(c.EraseGhost, false),
			Goify:       orDefault(c.Goify, false),
			Debug:       orDefault(c.Debug, false),
			PrintInternal: orDefault(c.PrintInternal, false),
			PrintVpr:    orDefault(c.PrintVpr, false),
			StreamErrs:  !orDefault(c.NoStreamErrors, false),
		},
		Backend:                    c.Backend.Value,
		Isolate:                    isolate,
		ChoppingUpperBound:         orDefault(c.ChoppingUpperBound, DefaultChoppingUpperBound),
		PackageTimeout:             orDefault(c.PackageTimeout, DefaultPackageTimeout),
		Z3Exe:                      c.Z3Exe.Value,
		BoogieExe:                  c.BoogieExe.Value,
		LogLevel:                   orDefault(c.LogLevel, DefaultLogLevel),
		CacheFile:                  c.CacheFile.Value,
		ShouldParseOnly:            orDefault(c.ParseOnly, DefaultParseOnly),
		CheckOverflows:             orDefault(c.CheckOverflows, DefaultCheckOverflows),
		CheckConsistency:           orDefault(c.CheckConsistency, DefaultCheckConsistency),
		Int32bit:                   orDefault(c.Int32bit, DefaultInt32bit),
		CacheParserAndTypeChecker:  false, // caching does not make sense when using the CLI
		OnlyFilesWithHeader:        orDefault(c.OnlyFilesWithHeader, DefaultOnlyFilesWithHeader),
		AssumeInjectivityOnInhale:  orDefault(c.AssumeInjectivityOnInhale, DefaultAssumeInjectivityOnInhale),
		ParallelizeBranches:        orDefault(c.ParallelizeBranches, DefaultParallelizeBranches),
		ConditionalizePermissions:  orDefault(c.ConditionalizePermissions, DefaultConditionalizePermissions),
		Z3APIMode:                  orDefault(c.Z3APIMode, DefaultZ3APIMode),
		DisableNL:                  orDefault(c.DisableNL, DefaultDisableNL),
		MceMode:                    orDefault(c.MceMode, DefaultMCEMode),
		HyperMode:                  orDefault(c.HyperMode, DefaultHyperMode),
		EnableExperimentalHyperFeatures: orDefault(c.EnableExperimentalHyperFeatures, false),
		NoVerify:                   orDefault(c.NoVerify, DefaultNoVerify),
		NoStreamErrors:             orDefault(c.NoStreamErrors, false),
		ParseAndTypeCheckMode:      orDefault(c.ParseAndTypeCheckMode, DefaultParseAndTypeCheckMode),
		RequireTriggers:            orDefault(c.RequireTriggers, DefaultRequireTriggers),
		DisableSetAxiomatization:   orDefault(c.DisableSetAxiomatization, DefaultDisableSetAxiomatization),
		UnsafeWildcardOptimization: orDefault(c.UnsafeWildcardOptimization, DefaultUnsafeWildcardOptimization),
		MoreJoins:                  orDefault(c.MoreJoins, DefaultMoreJoins),
		EnableExperimentalFriendClauses: orDefault(c.EnableExperimentalFriendClauses, false),
		AssertTimeout:              c.AssertTimeout.Value,
	}
}

// ---- InputConfig factories ---------------------------------------------------------------------

// InputConfigFromGobraInstallCfg mirrors InputConfig.fromGobraInstallCfg.
func InputConfigFromGobraInstallCfg(cfg GobraInstallCfg, configDir string) InputConfig {
	resolved := cfg.ResolvePaths(configDir)
	return InputConfig{
		Z3Exe:     optionFromPtr("z3Exe", resolved.Z3Path),
		BoogieExe: optionFromPtr("boogieExe", resolved.BoogiePath),
	}
}

// InputConfigFromVerificationJobCfg mirrors InputConfig.fromVerificationJobCfg.
func InputConfigFromVerificationJobCfg(cfg VerificationJobCfg, configDir string) InputConfig {
	r := cfg.ResolvePaths(configDir)
	var pkgDirs *[]string
	if r.PkgPath != nil {
		pkgDirs = &[]string{*r.PkgPath}
	}
	var backend *ViperBackend
	if r.Backend != nil {
		b := *r.Backend
		backend = &b
	}
	var backendOpt InputConfigOption[ViperBackend]
	backendOpt = optionFromPtr("backend", backend)
	var moreJoins *MoreJoinsMode
	if r.MoreJoins != nil {
		m := *r.MoreJoins
		moreJoins = &m
	}
	var mce *MCEMode
	if r.MceMode != nil {
		m := *r.MceMode
		mce = &m
	}
	return InputConfig{
		Input:                      optionFromPtrSlice("input", r.InputFiles),
		Directory:                  optionFromPtrSlice("directory", pkgDirs),
		Recursive:                  optionFromPtr("recursive", r.Recursive),
		ProjectRoot:                optionFromPtr("projectRoot", r.ProjectRoot),
		ModuleName:                 optionFromPtr("moduleName", r.Module),
		Include:                    optionFromPtrSlice("include", r.Includes),
		Backend:                    backendOpt,
		PrintVpr:                   optionFromPtr("printVpr", r.PrintVpr),
		ChoppingUpperBound:         optionFromPtr("choppingUpperBound", r.Chop),
		CheckOverflows:             optionFromPtr("checkOverflows", r.Overflow),
		CheckConsistency:           optionFromPtr("checkConsistency", r.CheckConsistency),
		OnlyFilesWithHeader:        optionFromPtr("onlyFilesWithHeader", r.OnlyFilesWithHeader),
		AssumeInjectivityOnInhale:  optionFromPtr("assumeInjectivityOnInhale", r.AssumeInjectivityInhale),
		ParallelizeBranches:        optionFromPtr("parallelizeBranches", r.ParallelizeBranches),
		ConditionalizePermissions:  optionFromPtr("conditionalizePermissions", r.ConditionalizePermissions),
		MoreJoins:                  optionFromPtr("moreJoins", moreJoins),
		MceMode:                    optionFromPtr("mceMode", mce),
		RequireTriggers:            optionFromPtr("requireTriggers", r.RequireTriggers),
		AssertTimeout:              optionFromPtr("assertTimeout", r.AssertTimeout),
	}
}

func optionFromPtr[T any](name string, p *T) InputConfigOption[T] {
	if p == nil {
		return NoOption[T](name)
	}
	return SomeOption(name, *p)
}

func optionFromPtrSlice[T any](name string, p *[]T) InputConfigOption[[]T] {
	if p == nil {
		return NoOption[[]T](name)
	}
	return SomeOption(name, *p)
}

// InputConfigFromOtherArgs mirrors InputConfig.fromOtherArgs, using the native ScallopGobraConfig translation
// (config_cli.go). Help and version requests go through CLIExitHandler, as Scala's Compat.exit does.
// Parse failures become a ConfigError with the same prefix as the Scala catch-all.
func InputConfigFromOtherArgs(args []string) (InputConfig,ConfigErrors) {
    return inputConfigFromOtherArgsWithScopedExit(args,nil)
}
func inputConfigFromOtherArgsWithScopedExit(args []string,owner *ScopedCLIExitOwner)(cfg InputConfig,errs ConfigErrors){
	failed := func(err error) (InputConfig, ConfigErrors) {
		return InputConfig{}, ConfigErrors{reporting.NewConfigError(fmt.Sprintf("Failed to parse 'other' args: %s", err.Error()))}
	}
	// `case e: Exception` also catches the exceptions that Scallop does not handle.
	defer func() {
		switch failure := recover().(type) {
		case nil:
		case *CLIException:
			cfg, errs = failed(failure)
		case *util.LogicException:
			cfg, errs = failed(failure)
		default:
			panic(failure)
		}
	}()
	parsed, exit, err := ParseCLIArgs(args)
	if exit != nil {
        if owner!=nil{owner.Request(*exit,true)}else{CLIExitHandler(*exit)}
		return InputConfig{}, ConfigErrors{reporting.NewConfigError("help or version requested, but CLIExitHandler returned")}
	}
	if err != nil {
		return failed(err)
	}
	return parsed, nil
}

// InputConfigParseCliArgs mirrors InputConfig.parseCliArgs: relative paths are resolved against resolveTo.
func InputConfigParseCliArgs(args []string, resolveTo *string) (InputConfig, ConfigErrors) {
    return inputConfigParseCliArgsWithScopedExit(args,resolveTo,nil)
}
func InputConfigParseCliArgsForScopedCLI(args []string,resolveTo *string,owner *ScopedCLIExitOwner)(InputConfig,ConfigErrors){
    if owner==nil{util.Violation("scoped in-file Config requires its actual exit owner")}
    return inputConfigParseCliArgsWithScopedExit(args,resolveTo,owner)
}
func inputConfigParseCliArgsWithScopedExit(args []string,resolveTo *string,owner *ScopedCLIExitOwner)(InputConfig,ConfigErrors){
	cfg, errs := inputConfigFromOtherArgsWithScopedExit(args,owner)
	if len(errs) > 0 {
		return cfg, errs
	}
	if resolveTo == nil {
		return cfg, nil
	}
	absBase := absolutePath(*resolveTo)
	resolve := func(p string) string { return resolvePath(absBase, p) }
	if cfg.Include.Value != nil {
		cfg.Include = SomeOption(cfg.Include.Name, mapStrings(*cfg.Include.Value, resolve))
	}
	if cfg.ProjectRoot.Value != nil {
		cfg.ProjectRoot = SomeOption(cfg.ProjectRoot.Name, resolve(*cfg.ProjectRoot.Value))
	}
	if cfg.CacheFile.Value != nil {
		cfg.CacheFile = SomeOption(cfg.CacheFile.Name, resolve(*cfg.CacheFile.Value))
	}
	if cfg.Z3Exe.Value != nil {
		cfg.Z3Exe = SomeOption(cfg.Z3Exe.Name, resolve(*cfg.Z3Exe.Value))
	}
	if cfg.BoogieExe.Value != nil {
		cfg.BoogieExe = SomeOption(cfg.BoogieExe.Name, resolve(*cfg.BoogieExe.Value))
	}
	return cfg, nil
}

func mapStrings(xs []string, f func(string) string) []string {
	out := make([]string, 0, len(xs))
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

// ---- RawConfig and the mode configs ------------------------------------------------------------

// RawConfig converts a mode-specific configuration into a Config (Scala trait RawConfig).
type RawConfig interface {
	Config() (Config, ConfigErrors)
}

// createConfig mirrors RawConfig.createConfig: all Config fields from the base options.
func createConfig(b BaseConfig, pkgs PackageInputMap) Config {
	return Config{
		GobraDirectory:      b.GobraDirectory,
		PackageInfoInputMap: pkgs,
		ModuleName:          b.ModuleName,
		IncludeDirs:         b.IncludeDirs,
		ProjectRoot:         DefaultProjectRoot(), // createConfig leaves projectRoot at its default
		Reporter:            reporterOf(b.Reporter),
		AbortSignal:         &util.AbortSignal{},
		Backend:             b.Backend,
		Isolate:             b.Isolated(),
		ChoppingUpperBound:  b.ChoppingUpperBound,
		PackageTimeout:      b.PackageTimeout,
		Z3Exe:               b.Z3Exe,
		BoogieExe:           b.BoogieExe,
		LogLevel:            b.LogLevel,
		CacheFile:           b.CacheFile,
		ShouldParse:         b.ShouldParse(),
		ShouldTypeCheck:     b.ShouldTypeCheck(),
		ShouldDesugar:       b.ShouldDesugar(),
		ShouldViperEncode:   b.ShouldViperEncode(),
		CheckOverflows:      b.CheckOverflows,
		CheckConsistency:    b.CheckConsistency,
		ShouldVerify:        b.ShouldVerify(),
		ShouldChop:          b.ShouldChop(),
		Int32bit:            b.Int32bit,
		CacheParserAndTypeChecker: b.CacheParserAndTypeChecker,
		OnlyFilesWithHeader: b.OnlyFilesWithHeader,
		AssumeInjectivityOnInhale: b.AssumeInjectivityOnInhale,
		ParallelizeBranches: b.ParallelizeBranches,
		ConditionalizePermissions: b.ConditionalizePermissions,
		Z3APIMode:           b.Z3APIMode,
		DisableNL:           b.DisableNL,
		MceMode:             b.MceMode,
		HyperMode:           b.HyperMode,
		EnableExperimentalHyperFeatures: b.EnableExperimentalHyperFeatures,
		NoStreamErrors:      b.NoStreamErrors,
		ParseAndTypeCheckMode: b.ParseAndTypeCheckMode,
		RequireTriggers:     b.RequireTriggers,
		DisableSetAxiomatization: b.DisableSetAxiomatization,
		UnsafeWildcardOptimization: b.UnsafeWildcardOptimization,
		MoreJoins:           b.MoreJoins,
		EnableExperimentalFriendClauses: b.EnableExperimentalFriendClauses,
		AssertTimeout:       b.AssertTimeout,
		TaskName:            DefaultTaskName,
	}
}

// reporterOf returns the configured reporter, or the Scala default StdIOReporter when none is set.
func reporterOf(r GobraReporter) GobraReporter {
	if r == nil {
		return reporting.NewStdIOReporter()
	}
	return r
}

// NoInputModeConfig is the mode used when inputs are optional (e.g. parsing in-file configs).
type NoInputModeConfig struct{ BaseConfig BaseConfig }

func (m NoInputModeConfig) Config() (Config, ConfigErrors) {
    cfg:=createConfig(m.BaseConfig,nil)
    cfg.sourcePackageInputs=buildSourceConfigPackageMap(nil)
    return cfg,nil
}

// FileModeConfig is the -i mode.
type FileModeConfig struct {
	InputFiles []string
	BaseConfig BaseConfig
}

func (m FileModeConfig) Config() (Config, ConfigErrors) {
	if len(m.InputFiles) == 0 {
		return Config{}, ConfigErrors{reporting.NewConfigError("no input files have been provided")}
	}
	sources := make([]Source, 0, len(m.InputFiles))
	for _, p := range m.InputFiles {
		sources = append(sources, FileSource{Filename: p})
	}
	// Files are trusted to belong to one package; the first source's package info keys the map.
	// Scala passes inputFiles.head (the file path) as the second argument of getPackageInfo.
	perrs, pkg := GetPackageInfo(sources[0], m.InputFiles[0])
	if pkg == nil {
		return Config{}, parserErrorsToVerifier(perrs)
	}
    return createConfigWithSourcePackageMap(m.BaseConfig,buildSourceConfigPackageMap([]sourceConfigPackageMapping{{pkg,sources}})),nil
}

func parserErrorsToVerifier(perrs []*reporting.ParserError) ConfigErrors {
	out := make(ConfigErrors, 0, len(perrs))
	for _, e := range perrs {
		out = append(out, e)
	}
	return out
}

// getSources mirrors PackageAndRecursiveModeConfig.getSources. PackageResolver.getSourceFiles uses none of the
// builtin resources, so it needs no loaded resolver.
func getSources(directory string, recursive, onlyFilesWithHeader bool) []Source {
	resources := PackageResolver{}.GetSourceFiles(NewFileResource(rt.NewPath(directory), false), recursive, onlyFilesWithHeader)
	sources := make([]Source, len(resources))
	for i, resource := range resources {
		sources[i] = resource.AsSource()
		// we do not need the underlying resources anymore, thus close them:
		resource.Close()
	}
	return sources
}

// PackageModeConfig is the -p mode.
type PackageModeConfig struct {
	ProjectRoot      string
	InputDirectories []string
	BaseConfig       BaseConfig
}

func (m PackageModeConfig) Config() (Config, ConfigErrors) {
    // Source first maps all directories and partitions errors from the
    // successful mapping vector. Only after no errors does .toMap run.
    var mappings []sourceConfigPackageMapping
	var errs ConfigErrors
	for _, dir := range m.InputDirectories {
		sources := getSources(dir, false, m.BaseConfig.OnlyFilesWithHeader)
		if len(sources) == 0 {
			errs = append(errs, reporting.NewConfigError(fmt.Sprintf("no sources found in directory %s", dir)))
			continue
		}
		perrs, pkg := GetPackageInfo(sources[0], m.ProjectRoot)
		if pkg == nil {
			errs = append(errs, parserErrorsToVerifier(perrs)...)
			continue
		}
        mappings=append(mappings,sourceConfigPackageMapping{pkg,sources})
	}
	if len(errs) > 0 {
		return Config{}, errs
	}
    return createConfigWithSourcePackageMap(m.BaseConfig,buildSourceConfigPackageMap(mappings)),nil
}

// RecursiveModeConfig is the -r mode.
type RecursiveModeConfig struct {
	ProjectRoot     string
	IncludePackages []string
	ExcludePackages []string
	BaseConfig      BaseConfig
}

func (m RecursiveModeConfig) Config() (Config, ConfigErrors) {
	sources := getSources(m.ProjectRoot, true, m.BaseConfig.OnlyFilesWithHeader)
    var pairs []sourceRecursiveConfigPair
	var errs ConfigErrors
	for _, s := range sources {
		perrs, pkg := GetPackageInfo(s, m.ProjectRoot)
		if pkg == nil {
			errs = append(errs, parserErrorsToVerifier(perrs)...)
			continue
		}
        pairs=append(pairs,sourceRecursiveConfigPair{s,pkg})
	}
	if len(errs) > 0 {
		return Config{}, errs
	}
    // Original successful source-pair Vector groupBy, map transform,
    // and two separate Map.filter operations retain their actual factory.
    nonEmpty:=buildRecursiveSourceConfigPackageMap(pairs,m.IncludePackages,m.ExcludePackages)
    if nonEmpty.inputs.Len()==0{
        return Config{},ConfigErrors{reporting.NewConfigError("No packages have been found that should be verified")}
    }
    return createConfigWithSourcePackageMap(m.BaseConfig,nonEmpty),nil
}

func containsString(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

// ConfigFileModeConfig is the --config mode: a job file (gobra.json) plus the module file (gobra-mod.json)
// found in the same or a parent directory.
type ConfigFileModeConfig struct {
	ConfigFile string
}

const (
	verificationJobConfigFilename = "gobra.json"
	moduleConfigFilename          = "gobra-mod.json"
)

// isRegularFile is File.isFile.
func isRegularFile(path string) bool {
	info, err := os.Stat(path)
	return err == nil && info.Mode().IsRegular()
}

// resolvedJobConfigFile mirrors ConfigFileModeConfig.resolvedJobConfigFile: (file or none, errors).
func (m ConfigFileModeConfig) resolvedJobConfigFile() (*string, ConfigErrors) {
	if _, err := os.Stat(m.ConfigFile); err != nil {
		return nil, ConfigErrors{reporting.NewConfigError("The provided config path does not exist: " + absolutePath(m.ConfigFile))}
	}
	// if the user provides a path to a directory (presumably containing a Go package),
	// then we want to check whether a config file with the default filename is located within
	// that package:
	candidate := m.ConfigFile
	if !isRegularFile(candidate) {
		candidate = resolvePath(m.ConfigFile, verificationJobConfigFilename)
	}
	if isRegularFile(candidate) {
		return &candidate, nil
	}
	return nil, nil
}

// moduleConfigWithDir mirrors ConfigFileModeConfig.moduleConfigWithDir: walks up from the config file. As
// File.getParentFile is syntactic, the walk ends at the first component of a relative path.
func (m ConfigFileModeConfig) moduleConfigWithDir() (GobraModuleCfg, string, ConfigErrors) {
	searchDir, ok := m.ConfigFile, true
	if isRegularFile(m.ConfigFile) {
		searchDir, ok = parentFile(m.ConfigFile)
	}
	for ; ok; searchDir, ok = parentFile(searchDir) {
		candidate := resolvePath(searchDir, moduleConfigFilename)
		if isRegularFile(candidate) {
			cfg, errs := ReadGobraModuleCfg(candidate)
			if len(errs) > 0 {
				return GobraModuleCfg{}, "", errs
			}
			return cfg, searchDir, nil
		}
	}
	return GobraModuleCfg{}, "", ConfigErrors{reporting.NewConfigError(fmt.Sprintf(
		"Could not find module configuration file %s in the directory or a parent directory of %s", moduleConfigFilename, absolutePath(m.ConfigFile)))}
}

func (m ConfigFileModeConfig) Config() (Config, ConfigErrors) {
    return m.configWithScopedExit(nil)
}
func (m ConfigFileModeConfig) configWithScopedExit(owner *ScopedCLIExitOwner)(Config,ConfigErrors){
	jobConfigDir := m.ConfigFile
	if info, err := os.Stat(m.ConfigFile); err != nil || !info.IsDir() {
		parent, ok := parentFile(m.ConfigFile)
		if !ok {
			// As in Scala, `--config gobra.json` fails here, whereas `--config ./gobra.json` works.
			panic("java.lang.NullPointerException")
		}
		jobConfigDir = parent
	}

	moduleCfg, moduleConfigDir, errs := m.moduleConfigWithDir()
	if len(errs) > 0 {
		return Config{}, errs
	}
	// resolvedJobConfigFile is a Scala lazy val shared by verificationJobConfig
	// and the later log message. Resolve once for this configuration evaluation.
	resolvedJobFile, errs := m.resolvedJobConfigFile()
	if len(errs) > 0 {
		return Config{}, errs
	}
	jobCfg, errs := m.verificationJobConfig(resolvedJobFile)
	if len(errs) > 0 {
		return Config{}, errs
	}
	slog.Info("Using module config: " + resolvePath(moduleConfigDir, moduleConfigFilename))
	if resolvedJobFile != nil {
		slog.Info("Using job config: " + absolutePath(*resolvedJobFile))
	} else {
		slog.Info("No job config file found; using default-job config only from module config")
	}

	installCfg := GobraInstallCfg{}
	if moduleCfg.InstallationCfg != nil {
		installCfg = *moduleCfg.InstallationCfg
	}
	defaultJobCfg := VerificationJobCfg{}
	if moduleCfg.DefaultJobCfg != nil {
		defaultJobCfg = *moduleCfg.DefaultJobCfg
	}

	// module level: install > structured > other
	moduleOtherArgs, argErrs := listOrEmpty(defaultJobCfg.Other)
	if len(argErrs) > 0 {
		return Config{}, argErrs
	}
	if errs := ValidateOtherArgs(moduleOtherArgs); len(errs) > 0 {
		return Config{}, errs
	}
	moduleOtherConfig, errs := inputConfigFromOtherArgsWithScopedExit(moduleOtherArgs,owner)
	if len(errs) > 0 {
		return Config{}, errs
	}
	installConfig := InputConfigFromGobraInstallCfg(installCfg, moduleConfigDir)
	moduleStructured := InputConfigFromVerificationJobCfg(defaultJobCfg, moduleConfigDir)
	moduleLevel := installConfig.Merge(moduleStructured).Merge(moduleOtherConfig)

	// job level: structured > other
	jobOtherArgs, argErrs := listOrEmpty(jobCfg.Other)
	if len(argErrs) > 0 {
		return Config{}, argErrs
	}
	if errs := ValidateOtherArgs(jobOtherArgs); len(errs) > 0 {
		return Config{}, errs
	}
	jobOtherConfig, errs := inputConfigFromOtherArgsWithScopedExit(jobOtherArgs,owner)
	if len(errs) > 0 {
		return Config{}, errs
	}
	jobStructured := InputConfigFromVerificationJobCfg(jobCfg, jobConfigDir)
	jobLevel := jobStructured.Merge(jobOtherConfig)

	merged := jobLevel.OrElse(moduleLevel)

	final := merged
	if merged.Input.Value == nil && !isTrue(merged.Recursive) && merged.Directory.Value == nil {
		final.Directory = SomeOption(merged.Directory.Name, []string{jobConfigDir})
	}
	return final.configWithScopedExit(false,false,owner)
}

func listOrEmpty(p *[]*string) ([]string, ConfigErrors) {
	if p == nil {
		return nil, nil
	}
	args := make([]string, len(*p))
	for i, arg := range *p {
		if arg == nil {
			return nil, ConfigErrors{reporting.NewConfigError("Failed to parse 'other' args: null string element")}
		}
		args[i] = *arg
	}
	return args, nil
}

// verificationJobConfig mirrors ConfigFileModeConfig.verificationJobConfig: optional gobra.json.
func (m ConfigFileModeConfig) verificationJobConfig(file *string) (VerificationJobCfg, ConfigErrors) {
	if file == nil {
		return VerificationJobCfg{}, nil
	}
	return ReadVerificationJobCfg(*file)
}
