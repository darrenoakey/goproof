// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Gobrafier.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 (blob a492fe18c341983b951b553873b8c3163646a7b1).
package frontend

import (
	"regexp"
	"strconv"
	"strings"
	"unicode/utf8"

	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

func gobrafierMultilineComment(str string) string  { return `/\*\s?@\s*` + str + `\s*@\s?\*/` }
func gobrafierSinglelineComment(str string) string { return `//\s?@\s*` + str + `\s*` }

// Keywords used in Goified files.
const (
	gobrafierGhostParameters      = "ghost-parameters:"
	gobrafierGhostResults         = "ghost-results:"
	gobrafierAddressableVariables = "addressable:"
	gobrafierWithKeyword          = "with:"
	gobrafierUnfoldingKeyword     = "unfolding:"
	gobrafierGhostKeyword         = "ghost"
	gobrafierFuncKeyword          = "func"
	gobrafierPureKeyword          = "pure"
	gobrafierReturnKeyword        = "return"
)

// Regular expression patterns used in the regular expressions. They are kept in
// java.util.regex syntax; compileGobrafierRegex binds them to Go's engine.
const (
	gobrafierIdentifier         = `(\S+?)`
	gobrafierArgs               = `(.*?)`
	gobrafierArgList            = `\((.*?)\)`
	gobrafierFunctionInvocation = gobrafierIdentifier + gobrafierArgList
	gobrafierFunctionDecl       = gobrafierFuncKeyword + `\s+` + gobrafierIdentifier + `\s*` + gobrafierArgList + `\s*(` + gobrafierArgList + `)?`
	gobrafierClosureSpec        = gobrafierIdentifier + `\{([^@]*)\}`
	gobrafierSpec               = `(.*?)`
	gobrafierVars               = `(.*?)`
	gobrafierPredicate          = `(.*?)`
	gobrafierAssignment         = gobrafierVars + `\s*(:=|=)\s*` + gobrafierVars
	// Scala writes `\s*` in front of this optional group. It is moved inside so
	// that, without a comment, all trailing whitespace belongs to the final
	// `\s*$`. Both forms match the same text with the same groups.
	gobrafierGoifiedComment = `(?:\s*[;]\s*(.*?))?`
)

// "(?s)" means that `.` matches even new-line characters
// "(?m)" means that `^` and `$` will match beginning and end of a line, respectively
var (
	gobrafierGhostParamsRegex  = compileGobrafierRegex(`(?s)` + gobrafierSinglelineComment(gobrafierGhostParameters+`(.*?)\n`+gobrafierSpec+gobrafierFunctionDecl))
	gobrafierGhostResultsRegex = compileGobrafierRegex(`(?s)` + gobrafierSinglelineComment(gobrafierGhostResults+`\s*(.*?)\n`+gobrafierSpec+gobrafierFunctionDecl))
	gobrafierReturnGhostRegex  = compileGobrafierRegex(`(?m)` + gobrafierReturnKeyword + `\s*` + gobrafierArgs + `\s*` + gobrafierSinglelineComment(gobrafierWithKeyword+`\s*`+gobrafierArgs) + `$`)
	gobrafierPureKeywordRegex  = compileGobrafierRegex(`(?m)` + gobrafierSinglelineComment(gobrafierPureKeyword+gobrafierSpec) + `$`)
	gobrafierAssignGhostRegex  = compileGobrafierRegex(`(?m)` + gobrafierAssignment + `\s*` + gobrafierSinglelineComment(gobrafierWithKeyword+`\s*`+gobrafierAssignment+gobrafierGoifiedComment) + `$`)

	gobrafierAddressableVariablesRegex        = compileGobrafierRegex(`(?m)(^.*?)\s*` + gobrafierSinglelineComment(gobrafierAddressableVariables) + gobrafierVars + `$`)
	gobrafierGhostInvocationSinglelineRegex   = compileGobrafierRegex(`(?m)` + gobrafierFunctionInvocation + `\s*` + gobrafierSinglelineComment(gobrafierWithKeyword+`\s*`+gobrafierArgs) + `$`)
	gobrafierGhostInvocationMultilineRegex    = compileGobrafierRegex(`(?m)` + gobrafierFunctionInvocation + `\s*` + gobrafierMultilineComment(gobrafierWithKeyword+`\s*`+gobrafierArgs))
	gobrafierGhostCallWithSpecSinglelineRegex = compileGobrafierRegex(`(?m)` + gobrafierFunctionInvocation + `\s*` + gobrafierMultilineComment(`as\s*`+gobrafierClosureSpec) + `\s*` + gobrafierSinglelineComment(gobrafierWithKeyword+`\s*`+gobrafierArgs) + `$`)
	gobrafierGhostCallWithSpecMultilineRegex  = compileGobrafierRegex(`(?m)` + gobrafierFunctionInvocation + `\s*` + gobrafierMultilineComment(`as\s*`+gobrafierClosureSpec) + `\s*` + gobrafierMultilineComment(gobrafierWithKeyword+`\s*`+gobrafierArgs))
	gobrafierUnfoldingAccessRegex             = compileGobrafierRegex(`(?m)` + gobrafierMultilineComment(gobrafierUnfoldingKeyword+gobrafierPredicate+`\s*`))
)

const gobrafierNonNewline = `[\t\r\f]`

var (
	gobrafierSinglelineMarker = regexp.MustCompile(`//` + javaRegexSpace + `?@` + javaRegexSpace + `*`)
	gobrafierMultilineOpening = regexp.MustCompile(`/\*` + javaRegexSpace + `?@` + gobrafierNonNewline + `*`)
	gobrafierMultilineClosing = regexp.MustCompile(gobrafierNonNewline + `*@` + javaRegexSpace + `?\*/`)

	gobrafierWhitespaceRun  = regexp.MustCompile(javaRegexSpace + `+`)
	gobrafierParamSeparator = regexp.MustCompile(javaRegexSpace + `*,` + javaRegexSpace + `*`)
)

// removeGoifyingComments removes the remaining goifying comments in the file.
func removeGoifyingComments(fileContent string) string {
	fileContent = gobrafierSinglelineMarker.ReplaceAllLiteralString(fileContent, "")
	fileContent = gobrafierMultilineOpening.ReplaceAllLiteralString(fileContent, "")
	return gobrafierMultilineClosing.ReplaceAllLiteralString(fileContent, "")
}

// gobrafierParens adds parenthesis around the given string.
func gobrafierParens(str string) string { return "(" + str + ")" }

// gobrafierBraces adds braces around the given string.
func gobrafierBraces(str string) string { return "{" + str + "}" }

// addGhostKeywordToParamsList adds ghost keywords between parameters.
func addGhostKeywordToParamsList(paramsList string) string {
	// java.lang.String.trim removes every character up to and including ' '.
	trimmed := strings.TrimFunc(paramsList, func(r rune) bool { return r <= ' ' })
	params := javaSplitResult(gobrafierParamSeparator.Split(gobrafierWhitespaceRun.ReplaceAllLiteralString(trimmed, " "), -1))
	ghostParams := make([]string, len(params))
	for i, v := range params {
		ghostParams[i] = gobrafierGhostKeyword + " " + v
	}
	return strings.Join(ghostParams, ", ")
}

// splitGobrafierArgList splits a string with a list of addressable variables into
// a list of all identifiers of the addressable variables.
func splitGobrafierArgList(argList string) []string {
	return javaSplitResult(strings.Split(strings.ReplaceAll(argList, " ", ""), ","))
}

// gobrafierSeparator is the separator between actual and ghost entries of a list.
func gobrafierSeparator(actual, ghost string) string {
	if actual == "" || ghost == "" {
		return ""
	}
	return ", "
}

// Gobrafy converts a .go program with annotations in comments to a .gobra program.
// Does not apply any transformations if a .gobra program is provided.
func Gobrafy(source Source) Source {
	isGoFile := func(path string) bool { return strings.HasSuffix(path, "."+GoExtension) }

	if isGoFile(source.Name()) {
		return TransformableSource{source}.TransformContent(GobrafyContent(source.SourceContent()))
	}
	return source // is not a go file, keep the source unchanged
}

// GobrafyContent is the String overload of Scala's gobrafy.
func GobrafyContent(content string) string {
	// Replace ghost-parameters annotations by adding ghost parameters
	// back to the function parameters.
	newFileContents := gobrafierGhostParamsRegex.replaceAllIn(content, func(m gobrafierMatch) string {
		ghostParamsList := m.group(1)
		functionSpec := m.group(2)
		functionName := m.group(3)
		actualParams := m.group(4)
		returns := m.group(5) // empty if unmatched

		separator := ", "
		if actualParams == "" {
			separator = ""
		}
		return "\n" + // added to maintain line consistency
			functionSpec +
			"func " +
			functionName +
			gobrafierParens(actualParams+separator+addGhostKeywordToParamsList(ghostParamsList)) +
			" " +
			returns
	})

	// Replace ghost-results annotations by adding ghost results
	// back to the function results.
	newFileContents = gobrafierGhostResultsRegex.replaceAllIn(newFileContents, func(m gobrafierMatch) string {
		ghostReturns := m.group(1)
		functionSpec := m.group(2)
		functionName := m.group(3)
		params := m.group(4)
		actualReturns := m.group(5) // includes its parentheses; empty if unmatched

		trailing := ""
		if !m.matched(5) {
			trailing = " " // add an additional space if no returns have existed before
		}
		return "\n" + // added to maintain line consistency
			functionSpec +
			"func " +
			functionName +
			gobrafierParens(params) +
			" " +
			gobrafierParens(actualReturns+gobrafierSeparator(actualReturns, ghostReturns)+addGhostKeywordToParamsList(ghostReturns)) +
			trailing
	})

	// Add Ghost parameter list to the end of the return statement.
	newFileContents = gobrafierReturnGhostRegex.replaceAllIn(newFileContents, func(m gobrafierMatch) string {
		actualValues := m.group(1)
		ghostValues := m.group(2)

		return "return " + actualValues + gobrafierSeparator(actualValues, ghostValues) + ghostValues
	})

	// Add pure keyword to function declaration.
	newFileContents = gobrafierPureKeywordRegex.replaceAllIn(newFileContents, func(m gobrafierMatch) string {
		spec := m.group(1)

		return "pure" + spec
	})

	// Add ghost variables back to both sides of assignment.
	newFileContents = gobrafierAssignGhostRegex.replaceAllIn(newFileContents, func(m gobrafierMatch) string {
		actualLhs := m.group(1)
		actualOperator := m.group(2)
		actualRhs := m.group(3)
		ghostLhs := m.group(4)
		// ghostOperator := m.group(5) // unused
		ghostRhs := m.group(6)
		comment := m.group(7) // empty if unmatched

		lhsSeparator := ", "
		if actualLhs == "" {
			lhsSeparator = ""
		}
		if comment != "" {
			comment = "// @ " + comment
		}
		return actualLhs +
			lhsSeparator +
			ghostLhs + " " +
			actualOperator + " " +
			actualRhs +
			gobrafierSeparator(actualRhs, ghostRhs) +
			ghostRhs +
			comment
	})

	// Add exclamation mark to all addressable variables.
	newFileContents = gobrafierAddressableVariablesRegex.replaceAllIn(newFileContents, func(m gobrafierMatch) string {
		addressableVariables := splitGobrafierArgList(m.group(2))
		code := m.group(1)

		for _, addrVar := range addressableVariables {
			// remove all control characters
			variable := strings.Map(func(r rune) rune {
				if r >= ' ' {
					return r
				}
				return -1
			}, addrVar)

			// As in Scala, the variable is both the pattern and part of the replacement.
			code = gobrafierRegex{expr: regexp.MustCompile(variable)}.replaceAllIn(code, func(gobrafierMatch) string {
				return variable + util.AddressabilityModifier
			})
		}

		return code
	})

	// Add ghost parameters back to method invocations.
	ghostInvocationTransformer := func(m gobrafierMatch) string {
		functionName := m.group(1)
		actualArgs := m.group(2)
		ghostArgs := m.group(3)

		return functionName + gobrafierParens(actualArgs+gobrafierSeparator(actualArgs, ghostArgs)+ghostArgs)
	}
	newFileContents = gobrafierGhostInvocationSinglelineRegex.replaceAllIn(newFileContents, ghostInvocationTransformer)
	newFileContents = gobrafierGhostInvocationMultilineRegex.replaceAllIn(newFileContents, ghostInvocationTransformer)

	// Add ghost parameters back to a call with spec.
	ghostCallWithSpecTransformer := func(m gobrafierMatch) string {
		functionName := m.group(1)
		actualArgs := m.group(2)
		specName := m.group(3)
		specParams := m.group(4)
		ghostArgs := m.group(5)

		return functionName +
			gobrafierParens(actualArgs+gobrafierSeparator(actualArgs, ghostArgs)+ghostArgs) +
			" as " + specName + gobrafierBraces(specParams)
	}
	newFileContents = gobrafierGhostCallWithSpecSinglelineRegex.replaceAllIn(newFileContents, ghostCallWithSpecTransformer)
	newFileContents = gobrafierGhostCallWithSpecMultilineRegex.replaceAllIn(newFileContents, ghostCallWithSpecTransformer)

	// Put unfolding expressions back.
	newFileContents = gobrafierUnfoldingAccessRegex.replaceAllIn(newFileContents, func(m gobrafierMatch) string {
		predInst := m.group(1)

		return "unfolding" + predInst + " in"
	})

	return removeGoifyingComments(newFileContents)
}

// The remainder binds the java.util.regex and scala.util.matching.Regex behaviour
// used above to Go's regexp package. Both engines prefer the same leftmost match;
// they differ in the predefined classes, line terminators and replacement strings.

const (
	javaRegexSpace    = `[ \t\n\x0B\f\r]`
	javaRegexNonSpace = `[^ \t\n\x0B\f\r]`
	// Without DOTALL, `.` excludes all of Java's line terminators.
	javaRegexDot = `[^\n\r\x{0085}\x{2028}\x{2029}]`
	// Consumed counterpart of a multiline `^`.
	javaRegexLineStart = `(?:\r\n|[\n\r\x{0085}\x{2028}\x{2029}])`
	// Multiline `$`: the empty group records the position, since Go has no lookahead.
	javaRegexLineEnd = `()(?:[\n\r\x{0085}\x{2028}\x{2029}]|\z)`
	// `\s*$`: as Java, never stops between '\r' and '\n'. Exactly one of the two
	// empty groups records the position.
	javaRegexSpacesLineEnd = `(?:\r*[ \t\n\x0B\f])*(?:\r+()(?:[\r\x{0085}\x{2028}\x{2029}]|\z)|` + javaRegexLineEnd + `)`
)

// gobrafierRegex is a compiled pattern. lineStart states that the pattern begins with
// a consumed line terminator followed by group 1. The last lineEnds groups are not part
// of the original pattern but record the position of a final `$`.
type gobrafierRegex struct {
	expr      *regexp.Regexp
	lineStart bool
	lineEnds  int
}

// compileGobrafierRegex compiles the subset of java.util.regex syntax used by the
// patterns of this file: a leading (?s) or (?m), a leading `(^`, and a final `$`.
func compileGobrafierRegex(pattern string) gobrafierRegex {
	pattern, dotAll := strings.CutPrefix(pattern, `(?s)`)
	pattern = strings.TrimPrefix(pattern, `(?m)`)

	result := gobrafierRegex{}
	prefix, suffix := "", ""
	if rest, ok := strings.CutPrefix(pattern, `(^`); ok {
		pattern, prefix, result.lineStart = `(`+rest, javaRegexLineStart, true
	}
	if rest, ok := strings.CutSuffix(pattern, `\s*$`); ok {
		pattern, suffix, result.lineEnds = rest, javaRegexSpacesLineEnd, 2
	} else if rest, ok := strings.CutSuffix(pattern, `$`); ok {
		pattern, suffix, result.lineEnds = rest, javaRegexLineEnd, 1
	}

	dot := javaRegexDot
	if dotAll {
		dot = `(?s:.)`
	}
	pattern = strings.NewReplacer(`\s`, javaRegexSpace, `\S`, javaRegexNonSpace, `.`, dot).Replace(pattern)
	result.expr = regexp.MustCompile(prefix + pattern + suffix)
	return result
}

// gobrafierMatch holds a match; indices are laid out as by FindStringSubmatchIndex.
type gobrafierMatch struct {
	text    string
	indices []int
	names   []string
}

func (m gobrafierMatch) groupCount() int { return len(m.indices)/2 - 1 }

// matched is false where Scala's group returns null.
func (m gobrafierMatch) matched(i int) bool { return m.indices[2*i] >= 0 }

// group returns the empty string for an unmatched group.
func (m gobrafierMatch) group(i int) string {
	if !m.matched(i) {
		return ""
	}
	return m.text[m.indices[2*i]:m.indices[2*i+1]]
}

// replaceAllIn corresponds to scala.util.matching.Regex.replaceAllIn. The replacer's
// result is a Java replacement string, i.e. `\` and `$` in it are interpreted.
func (r gobrafierRegex) replaceAllIn(target string, replacer func(gobrafierMatch) string) string {
	text, appended := target, 0
	if r.lineStart {
		// The start of the input is a line start, too.
		text, appended = "\n"+target, 1
	}
	var result strings.Builder
	for from := 0; from <= len(text); {
		indices := r.expr.FindStringSubmatchIndex(text[from:])
		if indices == nil {
			break
		}
		for i := range indices {
			if indices[i] >= 0 {
				indices[i] += from
			}
		}
		// Exclude consumed line terminators from the match.
		if r.lineStart {
			indices[0] = indices[2]
		}
		groups := len(indices) - 2*r.lineEnds
		for i := groups; i < len(indices); i += 2 {
			if indices[i] >= 0 {
				indices[1] = indices[i]
			}
		}
		match := gobrafierMatch{text: text, indices: indices[:groups], names: r.expr.SubexpNames()[:groups/2]}
		start, end := indices[0], indices[1]

		result.WriteString(text[appended:start])
		appendJavaReplacement(&result, match, replacer(match))
		appended = end

		from = end
		if start == end {
			if end == len(text) {
				break
			}
			_, width := utf8.DecodeRuneInString(text[end:])
			from += width
		}
	}
	result.WriteString(text[appended:])
	return result.String()
}

// appendJavaReplacement corresponds to the expansion performed by
// java.util.regex.Matcher.appendExpandedReplacement (OpenJDK 21+35).
// The match's names exclude the synthetic line-end capture groups.
func appendJavaReplacement(result *strings.Builder, m gobrafierMatch, replacement string) {
	for cursor := 0; cursor < len(replacement); {
		switch next := replacement[cursor]; next {
		case '\\':
			cursor++
			if cursor == len(replacement) {
				panic(rt.NewIllegalArgumentException("character to be escaped is missing"))
			}
			result.WriteByte(replacement[cursor])
			cursor++
		case '$':
			cursor++
			if cursor == len(replacement) {
				panic(rt.NewIllegalArgumentException("Illegal group reference: group index is missing"))
			}
			ref := -1
			if replacement[cursor] == '{' {
				cursor++
				begin := cursor
				for cursor < len(replacement) {
					c := replacement[cursor]
					if !(c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9') {
						break
					}
					cursor++
				}
				if begin == cursor {
					panic(rt.NewIllegalArgumentException("named capturing group has 0 length name"))
				}
				if cursor == len(replacement) || replacement[cursor] != '}' {
					panic(rt.NewIllegalArgumentException("named capturing group is missing trailing '}'"))
				}
				name := replacement[begin:cursor]
				if name[0] >= '0' && name[0] <= '9' {
					panic(rt.NewIllegalArgumentException("capturing group name {" + name + "} starts with digit character"))
				}
				for i := 1; i < len(m.names); i++ {
					if m.names[i] == name {
						ref = i
						break
					}
				}
				if ref < 0 {
					panic(rt.NewIllegalArgumentException("No group with name {" + name + "}"))
				}
				cursor++
			} else {
				ref = int(replacement[cursor]) - '0'
				if ref < 0 || ref > 9 {
					panic(rt.NewIllegalArgumentException("Illegal group reference"))
				}
				cursor++
				// Capture the largest legal group string.
				for cursor < len(replacement) {
					digit := int(replacement[cursor]) - '0'
					if digit < 0 || digit > 9 || m.groupCount() < ref*10+digit {
						break
					}
					ref = ref*10 + digit
					cursor++
				}
			}
			if ref > m.groupCount() {
				// Matcher.start(ref) checks the group index before reading it.
				// The native runtime has no separate IndexOutOfBoundsException.
				failure := rt.NewThrowable("java.lang.IndexOutOfBoundsException", "No group " + strconv.Itoa(ref))
				panic(&failure)
			}
			result.WriteString(m.group(ref))
		default:
			result.WriteByte(next)
			cursor++
		}
	}
}

// javaSplitResult drops trailing empty strings as java.lang.String.split does; an input
// without any separator is returned as is.
func javaSplitResult(parts []string) []string {
	if len(parts) == 1 {
		return parts
	}
	for len(parts) > 0 && parts[len(parts)-1] == "" {
		parts = parts[:len(parts)-1]
	}
	return parts
}
