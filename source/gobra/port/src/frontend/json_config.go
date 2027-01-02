// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/JsonConfig.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
//
// Source-only, not compiled.
//
// Translation notes:
//   - Reading follows json4s-native 4.1.0-M8 with DefaultFormats.withStrictOptionParsing, whose sources
//     were read for this port. Its parser is more lenient than encoding/json (e.g. it ignores commas) and
//     its extraction coerces numbers, so encoding/json is not used. Only what the three config classes
//     need is ported: Option, List[String], String, Int, Boolean and the ConfigEnumSerializers.
//   - Scala Option[T] fields are *T, and Scala List fields are slices.
//   - Decimal parsing uses the JSON4s exact-value rejection and BigDecimal zero/scale semantics
//     for the supported ASCII decimal grammar; Java-specific digit and exponent edge cases remain.
package frontend

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"reflect"
	"regexp"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf16"
	"unicode/utf8"

	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// ---- enum wrappers (ViperBackendJson / MCE / MoreJoins) ----------------------------------------

// ViperBackend is the value-level identity of Scala viper.gobra.backend.ViperBackend, keyed by its
// `value` string as in ViperBackends. Scala's ViperBackendJson.Backend wrapper has the same values.
//
// PROVISIONAL: CARBON and VSWITHCARBON are recognized and parsed, but the Carbon backend itself
// (viper.gobra.backend.ViperBackends.CarbonBackend / ViperServerWithCarbon implementation) is not
// ported. Nothing here substitutes Silicon for Carbon.
type ViperBackend string

const (
	BackendSilicon            ViperBackend = "SILICON"
	BackendCarbon             ViperBackend = "CARBON"
	BackendViperServerSilicon ViperBackend = "VSWITHSILICON"
	BackendViperServerCarbon  ViperBackend = "VSWITHCARBON"
)

// ViperBackendValues mirrors ViperBackendJsonConverter.values and ViperBackendConverter.values.
var ViperBackendValues = []ViperBackend{BackendSilicon, BackendCarbon, BackendViperServerSilicon, BackendViperServerCarbon}

// MCEMode is Scala MCE.Mode.
type MCEMode string

const (
	MCEDisabled MCEMode = "off"
	MCEOnDemand MCEMode = "od"
	MCEEnabled  MCEMode = "on"
)

// MCEModeValues mirrors MCEConverter.values.
var MCEModeValues = []MCEMode{MCEEnabled, MCEOnDemand, MCEDisabled}

// MoreJoinsMode is Scala MoreJoins.Mode. ViperValue is the Viper option number (silicon PR 823).
type MoreJoinsMode string

const (
	MoreJoinsDisabled MoreJoinsMode = "off"
	MoreJoinsImpure   MoreJoinsMode = "impure"
	MoreJoinsAll      MoreJoinsMode = "all"
)

// ViperValue mirrors MoreJoins.Mode.viperValue.
func (m MoreJoinsMode) ViperValue() int {
	switch m {
	case MoreJoinsImpure:
		return 1
	case MoreJoinsAll:
		return 2
	default:
		return 0
	}
}

// MoreJoinsValues mirrors MoreJoinsConverter.values.
var MoreJoinsValues = []MoreJoinsMode{MoreJoinsAll, MoreJoinsImpure, MoreJoinsDisabled}

// convertEnum is CliEnumConverter.CliEnum.convert. Scala raises a LogicException for an unexpected value.
func convertEnum[E ~string](values []E, s string) (E, error) {
	for _, v := range values {
		if string(v) == s {
			return v, nil
		}
	}
	return "", util.NewLogicException("Logic error: Unexpected value: " + s)
}

// ---- Resolvable --------------------------------------------------------------------------------

// resolvePath mirrors Resolvable.resolvePath: basePath.resolve(path) as a string. Path.resolve is purely
// syntactic; in particular, it keeps "." and "..", unlike filepath.Join.
func resolvePath(basePath, path string) string {
	base, child := cliFile(basePath), cliFile(path)
	switch {
	case child == "":
		return base
	case base == "" || child[0] == '/':
		return child
	case base == "/":
		return base + child
	default:
		return base + "/" + child
	}
}

// absolutePath is File.getAbsolutePath, which like Path.toAbsolutePath does not normalize the path.
func absolutePath(path string) string { return resolvePath(DefaultProjectRoot(), path) }

// parentFile is File.getParentFile; ok is false for null. A relative path with one component has no parent.
func parentFile(path string) (parent string, ok bool) {
	path = cliFile(path)
	i := strings.LastIndexByte(path, '/')
	switch {
	case i < 0 || path == "/":
		return "", false
	case i == 0:
		return "/", true
	default:
		return path[:i], true
	}
}

// resolveOptPath mirrors Resolvable.resolveOptPath.
func resolveOptPath(basePath string, path *string) *string {
	if path == nil {
		return nil
	}
	r := resolvePath(basePath, *path)
	return &r
}

// ---- top-level JSON objects --------------------------------------------------------------------

// GobraJsonConfig is the sealed trait marker for top-level JSON objects stored in files.
type GobraJsonConfig interface{ isGobraJsonConfig() }

// GobraModuleCfg is the Scala case class of the same name (gobra-mod.json).
type GobraModuleCfg struct {
	InstallationCfg *GobraInstallCfg    `json:"installation_cfg,omitempty"`
	DefaultJobCfg   *VerificationJobCfg `json:"default_job_cfg,omitempty"`
}

func (GobraModuleCfg) isGobraJsonConfig() {}

// ResolvePaths mirrors GobraModuleCfg.resolvePaths.
func (c GobraModuleCfg) ResolvePaths(basePath string) GobraModuleCfg {
	out := GobraModuleCfg{}
	if c.InstallationCfg != nil {
		v := c.InstallationCfg.ResolvePaths(basePath)
		out.InstallationCfg = &v
	}
	if c.DefaultJobCfg != nil {
		v := c.DefaultJobCfg.ResolvePaths(basePath)
		out.DefaultJobCfg = &v
	}
	return out
}

// GobraInstallCfg mirrors the Scala case class with default None values.
type GobraInstallCfg struct {
	Z3Path     *string `json:"z3_path,omitempty"`
	BoogiePath *string `json:"boogie_path,omitempty"`
}

// ResolvePaths mirrors GobraInstallCfg.resolvePaths.
func (c GobraInstallCfg) ResolvePaths(basePath string) GobraInstallCfg {
	return GobraInstallCfg{
		Z3Path:     resolveOptPath(basePath, c.Z3Path),
		BoogiePath: resolveOptPath(basePath, c.BoogiePath),
	}
}

// VerificationJobCfg mirrors the Scala case class of the same name. Field names and JSON keys follow
// the Scala constructor order.
type VerificationJobCfg struct {
	// AssertTimeout sets a timeout in milliseconds for Silicon assert operations. Ignored elsewhere.
	AssertTimeout             *int           `json:"assert_timeout,omitempty"`
	AssumeInjectivityInhale   *bool          `json:"assume_injectivity_inhale,omitempty"`
	Backend                   *ViperBackend  `json:"backend,omitempty"`
	CheckConsistency          *bool          `json:"check_consistency,omitempty"`
	Overflow                  *bool          `json:"overflow,omitempty"`
	ConditionalizePermissions *bool          `json:"conditionalize_permissions,omitempty"`
	OnlyFilesWithHeader       *bool          `json:"only_files_with_header,omitempty"`
	Includes                  *[]string      `json:"includes,omitempty"`
	InputFiles                *[]string      `json:"input_files,omitempty"`
	MceMode                   *MCEMode       `json:"mce_mode,omitempty"`
	Module                    *string        `json:"module,omitempty"`
	MoreJoins                 *MoreJoinsMode `json:"more_joins,omitempty"`
	// PkgPath is the package directory (becomes --directory). See ConfigFileModeConfig for the default.
	PkgPath             *string `json:"pkg_path,omitempty"`
	ParallelizeBranches *bool   `json:"parallelize_branches,omitempty"`
	PrintVpr            *bool   `json:"print_vpr,omitempty"`
	ProjectRoot         *string `json:"project_root,omitempty"`
	// Recursive mirrors the CLI recursive option; see the Scala comment for the module-level design note.
	Recursive       *bool     `json:"recursive,omitempty"`
	RequireTriggers *bool     `json:"require_triggers,omitempty"`
	Chop            *int      `json:"chop,omitempty"`
	// Other preserves explicit null list elements from Scala List[String].
	Other           *[]*string `json:"other,omitempty"`
}

func (VerificationJobCfg) isGobraJsonConfig() {}

// ResolvePaths mirrors VerificationJobCfg.resolvePaths: includes, input_files, pkg_path and
// project_root are resolved against basePath; everything else is copied unchanged.
func (c VerificationJobCfg) ResolvePaths(basePath string) VerificationJobCfg {
	out := c
	if c.Includes != nil {
		resolved := make([]string, 0, len(*c.Includes))
		for _, p := range *c.Includes {
			resolved = append(resolved, resolvePath(basePath, p))
		}
		out.Includes = &resolved
	}
	if c.InputFiles != nil {
		resolved := make([]string, 0, len(*c.InputFiles))
		for _, p := range *c.InputFiles {
			resolved = append(resolved, resolvePath(basePath, p))
		}
		out.InputFiles = &resolved
	}
	out.PkgPath = resolveOptPath(basePath, c.PkgPath)
	out.ProjectRoot = resolveOptPath(basePath, c.ProjectRoot)
	return out
}

// ---- reading and writing (GobraJsonConfigHandler) ----------------------------------------------

// JSONConfigErrors is the Left side of the Scala Either[Vector[VerifierError], C] result. A nil
// slice means Right.
type JSONConfigErrors = []reporting.VerifierError

// readJSONConfig is GobraJsonConfigHandler.fromJson: Serialization.read followed by resolvePaths.
func readJSONConfig[C any](file string, extract func(jsonValue, *json4sFields) (*C, error), resolve func(C, string) C) (C, JSONConfigErrors) {
	var none C
	if info, err := os.Stat(file); err != nil || !info.Mode().IsRegular() {
		return none, JSONConfigErrors{reporting.NewConfigError("JSON configuration file does not exist: " + absolutePath(file))}
	}
	// Files.readString is outside of Scala's try block, so its exceptions are not turned into a ConfigError.
	content := rt.NewPath(file).ReadString()
	if !utf8.ValidString(content) {
		panic(&rt.IOException{Throwable: rt.NewThrowable("java.nio.charset.MalformedInputException", "Input length = 1")})
	}
	failed := func(message string) (C, JSONConfigErrors) {
		return none, JSONConfigErrors{reporting.NewConfigError("Failed to parse JSON file: " + message)}
	}
	json, err := parseJSON4s(content)
	if err != nil {
		return failed(err.Error())
	}
	fields := &json4sFields{}
	config, err := extract(json, fields)
	if err != nil {
		if _, isMapping := err.(json4sMappingError); !isMapping {
			return failed("unknown error") // Extraction.extract wraps every other exception
		}
		return failed(err.Error())
	}
	parent, ok := parentFile(file)
	if !ok {
		return failed(`Cannot invoke "java.io.File.toPath()" because the return value of "java.io.File.getParentFile()" is null`)
	}
	if fields.nullPath {
		return failed("null") // Path.resolve(null) throws a NullPointerException without a message
	}
	return resolve(*config, parent), nil
}

// ReadVerificationJobCfg is GobraJsonConfigHandler.fromJson[VerificationJobCfg](file).
func ReadVerificationJobCfg(file string) (VerificationJobCfg, JSONConfigErrors) {
	return readJSONConfig(file, extractVerificationJobCfg, VerificationJobCfg.ResolvePaths)
}

// ReadGobraModuleCfg is GobraJsonConfigHandler.fromJson[GobraModuleCfg](file).
func ReadGobraModuleCfg(file string) (GobraModuleCfg, JSONConfigErrors) {
	return readJSONConfig(file, extractGobraModuleCfg, GobraModuleCfg.ResolvePaths)
}

// ToJSON is GobraJsonConfigHandler.toJson.
func ToJSON(c GobraJsonConfig) string {
	var out strings.Builder
	writeJSON4s(&out, reflect.ValueOf(c))
	return out.String()
}

// writeJSON4s is json4s' compact streaming writer. Fields that are None are omitted.
func writeJSON4s(out *strings.Builder, v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() {
			out.WriteString("null")
			return
		}
		writeJSON4s(out, v.Elem())
	case reflect.Struct:
		out.WriteByte('{')
		first := true
		for i := 0; i < v.NumField(); i++ {
			if v.Field(i).IsNil() {
				continue
			}
			if !first {
				out.WriteByte(',')
			}
			first = false
			name, _, _ := strings.Cut(v.Type().Field(i).Tag.Get("json"), ",")
			writeJSON4sString(out, name)
			out.WriteByte(':')
			writeJSON4s(out, v.Field(i))
		}
		out.WriteByte('}')
	case reflect.Slice:
		out.WriteByte('[')
		for i := 0; i < v.Len(); i++ {
			if i > 0 {
				out.WriteByte(',')
			}
			writeJSON4s(out, v.Index(i))
		}
		out.WriteByte(']')
	case reflect.String:
		writeJSON4sString(out, v.String())
	default:
		fmt.Fprint(out, v.Interface()) // Int and Boolean
	}
}

// writeJSON4sString is ParserUtil.quote with alwaysEscapeUnicode = false.
func writeJSON4sString(out *strings.Builder, s string) {
	out.WriteByte('"')
	for _, c := range s {
		switch {
		case c == '"' || c == '\\':
			out.WriteByte('\\')
			out.WriteRune(c)
		case c == '\b':
			out.WriteString(`\b`)
		case c == '\f':
			out.WriteString(`\f`)
		case c == '\n':
			out.WriteString(`\n`)
		case c == '\r':
			out.WriteString(`\r`)
		case c == '\t':
			out.WriteString(`\t`)
		case c <= 0x1f || 0x80 <= c && c < 0xa0 || 0x2000 <= c && c < 0x2100:
			fmt.Fprintf(out, `\u%04X`, c)
		default:
			out.WriteRune(c)
		}
	}
	out.WriteByte('"')
}

// ---- json4s: JValue ----------------------------------------------------------------------------

// jsonValue is org.json4s.JValue, restricted to the cases that the native parser produces.
type jsonValue interface{ isJSONValue() }

type (
	jsonNothing struct{}
	jsonNull    struct{}
	jsonString  string
	jsonInt     struct{ num *big.Int }
	jsonDouble  float64
	jsonBool    bool
	jsonObject  struct{ fields []*jsonField }
	jsonArray   struct{ elems []jsonValue }
)

// jsonField is JField, a (String, JValue) tuple. It is not a JValue.
type jsonField struct {
	name  string
	value jsonValue
}

func (jsonNothing) isJSONValue() {}
func (jsonNull) isJSONValue()    {}
func (jsonString) isJSONValue()  {}
func (jsonInt) isJSONValue()     {}
func (jsonDouble) isJSONValue()  {}
func (jsonBool) isJSONValue()    {}
func (*jsonObject) isJSONValue() {}
func (*jsonArray) isJSONValue()  {}

// showJSON4s is toString. The parser collects fields and elements in reverse, which is visible in
// the messages it raises before a value is complete.
func showJSON4s(v any, reversed bool) string {
	list := func(n int, show func(int) string) string {
		parts := make([]string, n)
		for i := range parts {
			if reversed {
				parts[n-1-i] = show(i)
			} else {
				parts[i] = show(i)
			}
		}
		return "List(" + strings.Join(parts, ", ") + ")"
	}
	switch v := v.(type) {
	case nil:
		return "null"
	case jsonNothing:
		return "JNothing"
	case jsonNull:
		return "JNull"
	case jsonString:
		return "JString(" + string(v) + ")"
	case jsonInt:
		return "JInt(" + v.num.String() + ")"
	case jsonDouble:
		return "JDouble(" + javaDoubleString(float64(v)) + ")"
	case jsonBool:
		return fmt.Sprintf("JBool(%t)", bool(v))
	case *jsonField:
		if v.value == nil {
			return "(" + v.name + ",null)"
		}
		return "(" + v.name + "," + showJSON4s(v.value, reversed) + ")"
	case *jsonObject:
		return "JObject(" + list(len(v.fields), func(i int) string { return showJSON4s(v.fields[i], reversed) }) + ")"
	case *jsonArray:
		return "JArray(" + list(len(v.elems), func(i int) string { return showJSON4s(v.elems[i], reversed) }) + ")"
	default:
		panic(fmt.Sprintf("unexpected JSON value %T", v))
	}
}

// javaDoubleString is java.lang.Double.toString, including signed zeros
// and the nonfinite spellings used by JSON4s/configuration diagnostics.
func javaDoubleString(d float64) string {
	return jdk21DoubleString(d)
}

// selectJSON4s is MonadicJValue.\ (nameToFind). A name that occurs several times yields a JArray.
func selectJSON4s(json jsonValue, name string) jsonValue {
	var find func(values []jsonValue) []jsonValue
	find = func(values []jsonValue) []jsonValue {
		var found []jsonValue
		for _, value := range values {
			switch v := value.(type) {
			case *jsonObject:
				for _, field := range v.fields {
					if field.name == name {
						found = append(found, field.value)
					}
				}
			case *jsonArray:
				found = append(found, find(v.elems)...)
			}
		}
		return found
	}
	array, isArray := json.(*jsonArray)
	if !isArray {
		array = &jsonArray{elems: []jsonValue{json}}
	}
	found := find(array.elems)
	switch {
	case len(found) == 0:
		return jsonNothing{}
	case len(found) == 1 && !isArray:
		return found[0]
	default:
		return &jsonArray{elems: found}
	}
}

// ---- json4s: extraction ------------------------------------------------------------------------

// json4sMappingError is org.json4s.MappingException.
type json4sMappingError struct{ msg string }

func (e json4sMappingError) Error() string { return e.msg }

// json4sFields collects the constructor arguments of one case class. Arguments are built in
// constructor order; the first failure is kept.
type json4sFields struct {
	json jsonValue
	err  error
	// nullPath records a null element in a list of paths, on which resolvePaths fails later.
	nullPath bool
}

// json4sClass is ClassInstanceBuilder.result for a case class whose parameters are all Options.
func json4sClass[C any](json jsonValue, outer *json4sFields, build func(*C, *json4sFields)) (*C, error) {
	config := new(C)
	if _, isNull := json.(jsonNull); isNull {
		schema := reflect.TypeOf(*config)
		names := make([]string, schema.NumField())
		for i := range names {
			names[i], _, _ = strings.Cut(schema.Field(i).Tag.Get("json"), ",")
		}
		return nil, json4sMappingError{"No value set for Option property: " + strings.Join(names, ", ")}
	}
	fields := &json4sFields{json: json}
	build(config, fields)
	outer.nullPath = outer.nullPath || fields.nullPath
	return config, fields.err
}

// json4sField is buildCtorArg for a parameter of type Option[T]. extract returns nil for null.
func json4sField[T any](f *json4sFields, target **T, name string, extract func(jsonValue) (*T, error)) {
	if f.err != nil {
		return
	}
	value := selectJSON4s(f.json, name)
	var err error
	if _, absent := value.(jsonNothing); absent {
		if _, isObject := f.json.(*jsonObject); isObject {
			return // the default, None
		}
		err = json4sMappingError{"No value set for Option property: " + name}
	} else {
		*target, err = extract(value)
	}
	if mapping, isMapping := err.(json4sMappingError); isMapping {
		err = json4sMappingError{"No usable value for " + name + "\n" + mapping.msg}
	}
	f.err = err
}

func cannotConvertJSON4s(json jsonValue, target string) error {
	return json4sMappingError{"Do not know how to convert " + showJSON4s(json, false) + " into " + target}
}

func extractJSON4sString(json jsonValue) (*string, error) {
	var s string
	switch v := json.(type) {
	case jsonNull:
		return nil, nil
	case jsonString:
		s = string(v)
	case jsonInt:
		s = v.num.String()
	case jsonDouble:
		s = javaDoubleString(float64(v))
	default:
		return nil, cannotConvertJSON4s(json, "class java.lang.String")
	}
	return &s, nil
}

func extractJSON4sInt(json jsonValue) (*int, error) {
	var i int
	switch v := json.(type) {
	case jsonNull:
		return nil, nil
	case jsonInt: // BigInt.intValue keeps the low 32 bits
		i = int(int32(new(big.Int).And(v.num, big.NewInt(math.MaxUint32)).Uint64()))
	case jsonDouble: // Double.toInt truncates and saturates
		i = int(max(math.MinInt32, min(math.MaxInt32, float64(v))))
	default:
		return nil, cannotConvertJSON4s(json, "int")
	}
	return &i, nil
}

func extractJSON4sBool(json jsonValue) (*bool, error) {
	switch v := json.(type) {
	case jsonNull:
		return nil, nil
	case jsonBool:
		b := bool(v)
		return &b, nil
	default:
		return nil, cannotConvertJSON4s(json, "boolean")
	}
}

// extractJSON4sStrings is CollectionBuilder for List[String]: null is the empty list, because
// strictArrayExtraction is not set, and null elements are kept.
func extractJSON4sStrings(json jsonValue) (*[]*string, error) {
	list := []*string{}
	switch v := json.(type) {
	case jsonNull:
	case *jsonArray:
		for _, elem := range v.elems {
			s, err := extractJSON4sString(elem)
			if err != nil {
				return nil, err
			}
			list = append(list, s)
		}
	default:
		shown := showJSON4s(json, false)
		return nil, json4sMappingError{"Expected collection but got " + shown + " for root " + shown + " and mapping List[String]"}
	}
	return &list, nil
}

// extractJSON4sPaths is extractJSON4sStrings for a list that resolvePaths resolves.
func extractJSON4sPaths(f *json4sFields) func(jsonValue) (*[]string, error) {
	return func(json jsonValue) (*[]string, error) {
		list, err := extractJSON4sStrings(json)
		if err != nil {
			return nil, err
		}
		paths := make([]string, len(*list))
		for i, path := range *list {
			if path == nil {
				f.nullPath = true
				continue
			}
			paths[i] = *path
		}
		return &paths, nil
	}
}

// extractJSON4sEnum is ConfigEnumSerializer's deserializer, which is only defined on strings.
func extractJSON4sEnum[E ~string](values []E, class string) func(jsonValue) (*E, error) {
	return func(json jsonValue) (*E, error) {
		s, isString := json.(jsonString)
		if !isString {
			return nil, json4sMappingError{"Can't convert " + showJSON4s(json, false) + " to interface viper.gobra.frontend." + class}
		}
		e, err := convertEnum(values, string(s))
		if err != nil {
			return nil, err
		}
		return &e, nil
	}
}

func extractGobraModuleCfg(json jsonValue, outer *json4sFields) (*GobraModuleCfg, error) {
	return json4sClass(json, outer, func(c *GobraModuleCfg, f *json4sFields) {
		json4sField(f, &c.InstallationCfg, "installation_cfg", func(v jsonValue) (*GobraInstallCfg, error) { return extractGobraInstallCfg(v, f) })
		json4sField(f, &c.DefaultJobCfg, "default_job_cfg", func(v jsonValue) (*VerificationJobCfg, error) { return extractVerificationJobCfg(v, f) })
	})
}

func extractGobraInstallCfg(json jsonValue, outer *json4sFields) (*GobraInstallCfg, error) {
	return json4sClass(json, outer, func(c *GobraInstallCfg, f *json4sFields) {
		json4sField(f, &c.Z3Path, "z3_path", extractJSON4sString)
		json4sField(f, &c.BoogiePath, "boogie_path", extractJSON4sString)
	})
}

func extractVerificationJobCfg(json jsonValue, outer *json4sFields) (*VerificationJobCfg, error) {
	return json4sClass(json, outer, func(c *VerificationJobCfg, f *json4sFields) {
		json4sField(f, &c.AssertTimeout, "assert_timeout", extractJSON4sInt)
		json4sField(f, &c.AssumeInjectivityInhale, "assume_injectivity_inhale", extractJSON4sBool)
		json4sField(f, &c.Backend, "backend", extractJSON4sEnum(ViperBackendValues, "ViperBackendJson$Backend"))
		json4sField(f, &c.CheckConsistency, "check_consistency", extractJSON4sBool)
		json4sField(f, &c.Overflow, "overflow", extractJSON4sBool)
		json4sField(f, &c.ConditionalizePermissions, "conditionalize_permissions", extractJSON4sBool)
		json4sField(f, &c.OnlyFilesWithHeader, "only_files_with_header", extractJSON4sBool)
		json4sField(f, &c.Includes, "includes", extractJSON4sPaths(f))
		json4sField(f, &c.InputFiles, "input_files", extractJSON4sPaths(f))
		json4sField(f, &c.MceMode, "mce_mode", extractJSON4sEnum(MCEModeValues, "MCE$Mode"))
		json4sField(f, &c.Module, "module", extractJSON4sString)
		json4sField(f, &c.MoreJoins, "more_joins", extractJSON4sEnum(MoreJoinsValues, "MoreJoins$Mode"))
		json4sField(f, &c.PkgPath, "pkg_path", extractJSON4sString)
		json4sField(f, &c.ParallelizeBranches, "parallelize_branches", extractJSON4sBool)
		json4sField(f, &c.PrintVpr, "print_vpr", extractJSON4sBool)
		json4sField(f, &c.ProjectRoot, "project_root", extractJSON4sString)
		json4sField(f, &c.Recursive, "recursive", extractJSON4sBool)
		json4sField(f, &c.RequireTriggers, "require_triggers", extractJSON4sBool)
		json4sField(f, &c.Chop, "chop", extractJSON4sInt)
		json4sField(f, &c.Other, "other", extractJSON4sStrings)
	})
}

// ---- json4s: native JsonParser -----------------------------------------------------------------

// json4sParseError is org.json4s.ParserUtil.ParseException.
type json4sParseError struct{ msg string }

func (e json4sParseError) Error() string { return e.msg }

// errJSON4sParsing replaces every exception of the parser that is not a ParseException.
var errJSON4sParsing = json4sParseError{"parsing failed"}

const (
	json4sEOF         = 0xffff // (-1).asInstanceOf[Char]
	json4sSegmentSize = 1000   // ParserUtil.defaultSegmentSize
)

// json4sParser is JsonParser.Parser together with its Buffer and the ValStack of astParser.
// Commas are whitespace to this parser, and colons only affect whether a string is a field name.
type json4sParser struct {
	input         []uint16
	pos           int
	segment       int // start of the buffer segment that contains pos; error messages do not look past it
	atEOF         bool
	eofIsFailure  bool
	blocks        []byte // '{' or '['
	fieldNameMode bool
	vals          []any // *jsonObject, *jsonArray or *jsonField
	root          jsonValue
}

// parseJSON4s is JsonParser.parse(content, useBigDecimalForDouble = false, useBigIntForLong = true).
func parseJSON4s(content string) (json jsonValue, err error) {
	defer func() {
		if failure := recover(); failure != nil {
			parseError, ok := failure.(json4sParseError)
			if !ok {
				panic(failure)
			}
			json, err = nil, parseError
		}
	}()
	p := &json4sParser{input: utf16.Encode([]rune(content)), fieldNameMode: true, root: jsonNothing{}}
	for p.step() {
	}
	return p.root, nil
}

func (p *json4sParser) fail(msg string) {
	cur := p.pos - p.segment
	start := p.segment + max(cur-20, 0)
	near := string(utf16.Decode(p.input[start : start+min(20, cur)]))
	panic(json4sParseError{msg + "\nNear: " + near})
}

func (p *json4sParser) next() uint16 {
	if p.pos == p.segment+json4sSegmentSize {
		p.segment = p.pos
	}
	if p.pos == len(p.input) {
		if p.eofIsFailure {
			panic(json4sParseError{"unexpected eof"})
		}
		p.atEOF = true
		return json4sEOF
	}
	c := p.input[p.pos]
	p.pos++
	return c
}

// back undoes next. The end of the input is reported again.
func (p *json4sParser) back() {
	if !p.atEOF {
		p.pos--
	}
}

func (p *json4sParser) inBlock(block byte) bool {
	return len(p.blocks) > 0 && p.blocks[len(p.blocks)-1] == block
}

func (p *json4sParser) popBlock() {
	if len(p.blocks) > 0 {
		p.blocks = p.blocks[:len(p.blocks)-1]
	}
}

// step processes one token; it returns false at the end of the input.
func (p *json4sParser) step() bool {
	switch c := p.next(); {
	case c == '{':
		p.blocks = append(p.blocks, '{')
		p.fieldNameMode = true
		p.vals = append(p.vals, &jsonObject{})
	case c == '}':
		p.popBlock()
		p.closeBlock(p.popVal())
	case c == '"':
		if p.fieldNameMode && p.inBlock('{') {
			p.vals = append(p.vals, &jsonField{name: p.parseString()})
		} else {
			p.fieldNameMode = true
			p.newValue(jsonString(p.parseString()))
		}
	case c == 't':
		p.literal("rue", "expected boolean", jsonBool(true))
	case c == 'f':
		p.literal("alse", "expected boolean", jsonBool(false))
	case c == 'n':
		p.literal("ull", "expected null", jsonNull{})
	case c == ':':
		if p.inBlock('[') {
			p.fail("Colon in an invalid position")
		}
		p.fieldNameMode = false
	case c == '[':
		p.blocks = append(p.blocks, '[')
		p.vals = append(p.vals, &jsonArray{})
	case c == ']':
		p.fieldNameMode = true
		p.popBlock()
		switch v := p.popVal().(type) {
		case *jsonArray:
			p.closeBlock(v)
		case nil:
			p.fail("expected object or array")
		default:
			p.fail("unexpected " + showJSON4s(v, true))
		}
	case c == ' ' || c == '\n' || c == ',' || c == '\r' || c == '\t':
	case c == json4sEOF:
		return false
	case unicode.IsDigit(rune(c)) || c == '-' || c == '+':
		p.fieldNameMode = true
		p.newValue(p.parseNumber(c))
	default:
		p.fail("unknown token " + string(rune(c)))
	}
	return true
}

func (p *json4sParser) literal(rest, message string, value jsonValue) {
	p.fieldNameMode = true
	for i := 0; i < len(rest); i++ {
		if p.next() != uint16(rest[i]) {
			p.fail(message)
		}
	}
	p.newValue(value)
}

// parseString is ParserUtil.unquote. An unknown escape sequence yields a backslash.
func (p *json4sParser) parseString() string {
	p.eofIsFailure = true
	var s []uint16
	for c := p.next(); c != '"'; c = p.next() {
		if c != '\\' {
			s = append(s, c)
			continue
		}
		switch c := p.next(); c {
		case '"', '\\', '/':
			s = append(s, c)
		case 'b':
			s = append(s, '\b')
		case 'f':
			s = append(s, '\f')
		case 'n':
			s = append(s, '\n')
		case 'r':
			s = append(s, '\r')
		case 't':
			s = append(s, '\t')
		case 'u':
			digits := []uint16{p.next(), p.next(), p.next(), p.next()}
			codePoint, err := strconv.ParseInt(string(utf16.Decode(digits)), 16, 32)
			if err != nil || codePoint < 0 {
				p.fail("unexpected string end")
			}
			s = append(s, uint16(codePoint))
		default:
			s = append(s, '\\')
		}
	}
	p.eofIsFailure = false
	return string(utf16.Decode(s))
}

// javaBigDecimal is the grammar of new java.math.BigDecimal(String); the group is the exponent.
var javaBigDecimal = regexp.MustCompile(`^[+-]?(?:[0-9]+\.?[0-9]*|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?$`)

func (p *json4sParser) parseNumber(first uint16) jsonValue {
	chars := []uint16{first}
	isDouble := false
	for {
		c := p.next()
		if c == '.' || c == 'e' || c == 'E' {
			isDouble = true
		} else if !unicode.IsDigit(rune(c)) && c != '-' && c != '+' {
			p.back()
			break
		}
		chars = append(chars, c)
	}
	text := string(utf16.Decode(chars))
	if !isDouble {
		num, ok := new(big.Int).SetString(text, 10)
		if !ok {
			panic(errJSON4sParsing)
		}
		return jsonInt{num}
	}
	match := javaBigDecimal.FindStringSubmatch(text)
	if match == nil {
		panic(errJSON4sParsing)
	}
	var exponent int64
	mantissa := text
	if match[1] != "" {
		var err error
		exponent, err = strconv.ParseInt(match[1], 10, 32)
		if err != nil {
			panic(errJSON4sParsing)
		}
		mantissa = text[:strings.IndexAny(text, "eE")]
	}
	unsigned := strings.TrimLeft(mantissa, "+-")
	whole, fraction, _ := strings.Cut(unsigned, ".")
	scale := int64(len(fraction)) - exponent
	if scale < math.MinInt32 || scale > math.MaxInt32 {
		panic(errJSON4sParsing)
	}
	// ParserUtil.parseDouble first constructs an exact Scala BigDecimal. Compare
	// its normalized decimal coefficient and power without constructing powers of ten.
	coefficient := strings.TrimLeft(whole+fraction, "0")
	if coefficient == "" {
		return jsonDouble(0) // BigDecimal has no negative mathematical zero
	}
	significant := strings.TrimRight(coefficient, "0")
	power := -scale + int64(len(coefficient)-len(significant))
	if !strings.HasPrefix(mantissa, "-") && significant == "22250738585072012" && power == -324 {
		panic(errJSON4sParsing) // exact ParserUtil.BrokenDouble, not rounded binary64
	}
	value, _ := strconv.ParseFloat(text, 64) // out of range yields an infinity or signed underflow zero, as doubleValue does
	return jsonDouble(value)
}

func (p *json4sParser) peekVal() any {
	if len(p.vals) == 0 {
		return nil
	}
	return p.vals[len(p.vals)-1]
}

func (p *json4sParser) popVal() any {
	top := p.peekVal()
	if top != nil {
		p.vals = p.vals[:len(p.vals)-1]
	}
	return top
}

// addField completes the field on top of the stack and adds it to the object below it.
func (p *json4sParser) addField(field *jsonField, value jsonValue) {
	p.popVal()
	switch object := p.peekVal().(type) {
	case *jsonObject:
		field.value = value
		object.fields = append(object.fields, field)
	case nil:
		p.fail("expected object or array")
	default:
		p.fail("unexpected " + showJSON4s(object, true))
	}
}

func (p *json4sParser) newValue(value jsonValue) {
	switch top := p.peekVal().(type) {
	case *jsonField:
		p.addField(top, value)
	case *jsonArray:
		top.elems = append(top.elems, value)
	default:
		p.fail("expected field or array")
	}
}

// closeBlock adds a completed value to the enclosing one. A value that is not a JValue is a
// MatchError in Scala.
func (p *json4sParser) closeBlock(v any) {
	value, isValue := v.(jsonValue)
	switch top := p.peekVal().(type) {
	case *jsonField:
		if !isValue {
			panic(errJSON4sParsing)
		}
		p.addField(top, value)
	case *jsonObject:
		p.fail("unexpected " + showJSON4s(top, true)) // a field was expected
	case *jsonArray:
		if !isValue {
			panic(errJSON4sParsing)
		}
		top.elems = append(top.elems, value)
	default:
		if !isValue {
			panic(errJSON4sParsing)
		}
		p.root = value
	}
}
