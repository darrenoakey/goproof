// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/ChopperUtil.scala at
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
package chopper

import (
	"fmt"
	"os"
	"strconv"
	"strings"
	"unicode/utf16"

	"gobra-direct/frontend"
	"gobra-direct/reporting"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

const GobraChopperFileLocation = "GobraChopper.conf"

// ComputeChoppedPrograms takes the two fields of BackendVerifier.Task to
// avoid a backend import cycle.
func ComputeChoppedPrograms(program *silver.Program, backtrack reporting.BackTrackInfo, pkgInfo *frontend.PackageInfo, config frontend.Config) []*silver.Program {
	selection := ComputeIsolateMap(config, pkgInfo)
	programs := PluginAwareChop(program, selection, rt.Some(config.ChoppingUpperBound), GetPenalty())
	for idx, chopped := range programs {
		sources := packageSources(config, pkgInfo)
		inputs := make([]string, len(sources))
		for i, source := range sources {
			inputs[i] = source.Name()
		}
		chopped := chopped
		message := reporting.NewChoppedViperMessage(inputs, idx, func() *silver.Program { return chopped }, func() reporting.BackTrackInfo { return backtrack })
		config.Reporter.Report(message)
	}
	return programs
}

func packageSources(config frontend.Config, pkgInfo *frontend.PackageInfo) []frontend.Source {
    // ChopperUtil.scala36,57. Keep Map.apply inside the report
    // loop and default member-position predicate. Explicit isolate
    // positions do not demand this lookup during selection.
    if config.ScopedStatsTaskLifetime()!=nil{return config.RequireScopedSourcePackageInputs(pkgInfo)}
	if sources, ok := config.PackageInfoInputMap[pkgInfo]; ok {
		return sources
	}
	// Scala uses PackageInfo.equals for map lookup, not pointer identity.
	for key, sources := range config.PackageInfoInputMap {
		if pkgInfo.Equals(key) {
			return sources
		}
	}
	// Map.apply fails with the key's Object.toString.
	panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: viper.gobra.frontend.PackageInfo@%x", uint32(pkgInfo.HashCode()))))
}

// ComputeIsolateMap returns Scala's Some(selection), including when the
// explicit list exists but is empty. Only verifiable member kinds can match.
func ComputeIsolateMap(config frontend.Config, pkgInfo *frontend.PackageInfo) rt.Option[func(silver.Member) bool] {
	var isolated func(*silver.SourcePosition) bool
	if positions := config.Isolate; positions != nil {
		isolated = func(target *silver.SourcePosition) bool {
			start, end := target.Start().Line(), target.Start().Line()
			if position, ok := target.End().Unpack(); ok {
				end = position.Line()
			}
			for _, p := range *positions {
				if start <= p.Line && p.Line <= end && isolateSameFile(rt.NewPath(p.Path), target.File()) {
					return true
				}
			}
			return false
		}
	} else {
		isolated = func(target *silver.SourcePosition) bool {
			for _, source := range packageSources(config, pkgInfo) {
				if (frontend.TransformableSource{Source: source}).Contains(target) {
					return true
				}
			}
			return false
		}
	}
	return rt.Some(func(member silver.Member) bool {
		switch member.(type) {
		case *silver.Method, *silver.Function, *silver.Predicate:
			info, ok := reporting.Source(member)
			return ok && isolated(info.Origin.Position())
		default:
			return false
		}
	})
}

// isolateSameFile is Files.isSameFile for left, a path of the default file system.
func isolateSameFile(left, right *rt.Path) bool {
	if left.Equals(right) {
		return true
	}
	// Members of bundled packages have a path of the resources' zip file system, which
	// is never the same file as one of the default file system.
	if !right.Equals(rt.NewPath(right.String())) {
		return false
	}
	a, err := os.Stat(left.String())
	if err != nil {
		panic(err)
	}
	b, err := os.Stat(right.String())
	if err != nil {
		panic(err)
	}
	return os.SameFile(a, b)
}

// GetPenalty loads the optional Java Properties configuration. Only a
// missing file selects Silver's default penalty object without overrides.
func GetPenalty() silver.Penalty[silver.Vertex] {
	file := rt.NewPath(GobraChopperFileLocation)
	if !file.Exists() {
		return silver.Default
	}
	settings := chopperProperties(file.ReadString())
	get := func(name string, fallback int) int {
		if val, err := strconv.ParseInt(settings[name], 10, 32); err == nil {
			return int(val)
		}
		return fallback
	}
	d := silver.PenaltyObj.DefaultPenaltyConfig()
	penalty := silver.NewPenaltyConfig(
		get("method_body", d.Method()),               // method
		get("method_spec", d.MethodSpec()),           // methodSpec
		get("function_body", d.Function()),           // function
		get("function_spec", d.Function()),           // functionSig; upstream uses function here.
		get("predicate_body", d.Predicate()),         // predicate
		get("predicate_spec", d.PredicateSig()),      // predicateSig
		get("field", d.Field()),                      // field
		get("domain_type", d.DomainType()),           // domainType
		get("domain_function", d.DomainFunction()),   // domainFunction
		get("domain_axiom", d.DomainAxiom()),         // domainAxiom
		get("threshold_shared", d.SharedThreshold()), // sharedThreshold
	)
	fmt.Println("Loaded chopper configuration from file.")
	return silver.NewDefaultImpl(penalty)
}

// chopperProperties implements the syntax of Properties.load(Reader):
// logical lines, Java whitespace and separators, and escaped keys/values.
func chopperProperties(contents string) map[string]string {
	const whitespace = " \t\f"
	contents = strings.ReplaceAll(strings.ReplaceAll(contents, "\r\n", "\n"), "\r", "\n")
	lines := strings.Split(contents, "\n")
	props := make(map[string]string)
logicalLines:
	for i := 0; i < len(lines); i++ {
		line := strings.TrimLeft(lines[i], whitespace)
		if line == "" || line[0] == '#' || line[0] == '!' {
			continue
		}
		for {
			end := strings.TrimRight(line, "\\")
			if (len(line)-len(end))%2 == 0 {
				break
			}
			line = line[:len(line)-1]
			if i+1 == len(lines) {
				break
			}
			i++
			next := strings.TrimLeft(lines[i], whitespace)
			// Properties.LineReader treats a comment as a new logical line
			// whenever the accumulated length is zero, including after a
			// continuation containing only the discarded backslash. A
			// comment cannot itself continue into the next property.
			if line == "" && next != "" && (next[0] == '#' || next[0] == '!') {
				continue logicalLines
			}
			line += next
		}
		keyEnd := 0
		for keyEnd < len(line) && !strings.ContainsRune("=:"+whitespace, rune(line[keyEnd])) {
			if line[keyEnd] == '\\' && keyEnd+1 < len(line) {
				keyEnd++
			}
			keyEnd++
		}
		value := strings.TrimLeft(line[keyEnd:], whitespace)
		if value != "" && (value[0] == '=' || value[0] == ':') {
			value = strings.TrimLeft(value[1:], whitespace)
		}
		props[unescapeChopperProperty(line[:keyEnd])] = unescapeChopperProperty(value)
	}
	return props
}

func unescapeChopperProperty(s string) string {
	units := utf16.Encode([]rune(s))
	out := make([]uint16, 0, len(units))
	for i := 0; i < len(units); i++ {
		c := units[i]
		if c == '\\' {
			i++
			c = units[i]
			switch c {
			case 't':
				c = '\t'
			case 'n':
				c = '\n'
			case 'r':
				c = '\r'
			case 'f':
				c = '\f'
			case 'u':
				if i+4 >= len(units) {
					panic(rt.NewIllegalArgumentException("Malformed \\uxxxx encoding."))
				}
				c = 0
				for _, digit := range units[i+1 : i+5] {
					c <<= 4
					switch {
					case '0' <= digit && digit <= '9':
						c += digit - '0'
					case 'a' <= digit && digit <= 'f':
						c += digit - 'a' + 10
					case 'A' <= digit && digit <= 'F':
						c += digit - 'A' + 10
					default:
						panic(rt.NewIllegalArgumentException("Malformed \\uxxxx encoding."))
					}
				}
				i += 4
			}
		}
		out = append(out, c)
	}
	return string(utf16.Decode(out))
}
