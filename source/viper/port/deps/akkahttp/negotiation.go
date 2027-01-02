// Source: deps akkahttp (library stand-in, not a Viper source file)

package akkahttp

import (
	"maps"
	"mime"
	"slices"
	"strconv"
	"strings"
)

// weightedRange is an element of an Accept or Accept-Charset header.
type weightedRange struct {
	name    string // lower-case, e.g. application/json, application/* or */*
	matches bool   // false if it has parameters that the offered type does not have
	params  int
	q       float64
}

// parseRanges returns the elements of all headers. A header that is not well-formed is ignored.
func parseRanges(headers []string, parse func(string) (weightedRange, bool)) []weightedRange {
	var ranges []weightedRange
	for _, header := range headers {
		var parsed []weightedRange
		wellFormed := true
		for _, item := range splitUnquoted(header) {
			r, ok := parse(strings.TrimSpace(item))
			wellFormed = wellFormed && ok
			parsed = append(parsed, r)
		}
		if wellFormed {
			ranges = append(ranges, parsed...)
		}
	}
	return ranges
}

// parseMediaRange parses an element of an Accept header.
func parseMediaRange(item string) (weightedRange, bool) {
	if rest, ok := strings.CutPrefix(item, "*"); ok && !strings.HasPrefix(rest, "/") {
		item = "*/*" + rest // sent by java.net.HttpURLConnection
	}
	name, params, err := mime.ParseMediaType(item)
	if err != nil || !strings.Contains(name, "/") {
		return weightedRange{}, false
	}
	q := 1.0
	if text, ok := params["q"]; ok {
		if parsed, err := strconv.ParseFloat(text, 32); err == nil {
			q = parsed
		}
		delete(params, "q")
	}
	r := weightedRange{name: name, params: len(params), q: q}
	if !strings.HasSuffix(name, "/*") {
		delete(params, "charset") // clients should use Accept-Charset
	}
	r.matches = len(params) == 0 // application/json has no parameters
	return r, 0 <= q && q <= 1
}

// acceptsMediaType is MediaTypeNegotiator.isAccepted for a media type without parameters.
func acceptsMediaType(headers []string, mediaType string) bool {
	ranges := parseRanges(headers, parseMediaRange)
	generality := func(r weightedRange) int {
		switch {
		case strings.HasPrefix(r.name, "*/"):
			return 2
		case strings.HasSuffix(r.name, "/*"):
			return 1
		default:
			return 0
		}
	}
	// The most specific range comes first.
	slices.SortStableFunc(ranges, func(a, b weightedRange) int {
		if d := generality(a) - generality(b); d != 0 {
			return d
		}
		if d := b.params - a.params; d != 0 {
			return d
		}
		return compareWeights(a, b)
	})
	mainType, _, _ := strings.Cut(mediaType, "/")
	return accepts(ranges, mediaType, mainType+"/*", "*/*")
}

// acceptsUtf8 is CharsetNegotiator.isAccepted(UTF-8).
func acceptsUtf8(headers []string) bool {
	ranges := parseRanges(headers, func(item string) (weightedRange, bool) {
		name, weight, weighted := strings.Cut(item, ";")
		name = strings.ToLower(strings.TrimSpace(name))
		if name == "utf8" {
			name = "utf-8"
		}
		if !weighted {
			return weightedRange{name: name, matches: true, q: 1}, name != ""
		}
		key, value, _ := strings.Cut(weight, "=")
		q, err := strconv.ParseFloat(strings.TrimSpace(value), 32)
		ok := name != "" && strings.EqualFold(strings.TrimSpace(key), "q") && err == nil && 0 <= q && q <= 1
		return weightedRange{name: name, matches: true, q: q}, ok
	})
	slices.SortStableFunc(ranges, func(a, b weightedRange) int {
		switch {
		case a.name == "*" && b.name == "*":
			return 0
		case a.name == "*":
			return 1
		case b.name == "*":
			return -1
		default:
			return compareWeights(a, b)
		}
	})
	return accepts(ranges, "utf-8", "*")
}

// compareWeights orders by decreasing q-value.
func compareWeights(a, b weightedRange) int {
	switch {
	case a.q > b.q:
		return -1
	case a.q < b.q:
		return 1
	default:
		return 0
	}
}

// accepts determines whether the first matching range has a positive q-value.
func accepts(ranges []weightedRange, names ...string) bool {
	if len(ranges) == 0 {
		return true
	}
	for _, r := range ranges {
		if r.matches && slices.Contains(names, r.name) {
			return r.q > 0
		}
	}
	return false
}

// splitUnquoted splits at the commas outside of quoted strings.
func splitUnquoted(header string) []string {
	var items []string
	start, quoted := 0, false
	for i := 0; i < len(header); i++ {
		switch c := header[i]; {
		case c == '\\' && quoted:
			i++
		case c == '"':
			quoted = !quoted
		case c == ',' && !quoted:
			items = append(items, header[start:i])
			start = i + 1
		}
	}
	return append(items, header[start:])
}

// fixedCharsetTypes are the most common registered media types that do not have an open charset:
// akka-http drops their charset parameter.
var fixedCharsetTypes = []string{
	applicationJson, "application/json-patch+json", "application/merge-patch+json", "application/problem+json",
	"application/vnd.api+json", "application/x-www-form-urlencoded", "application/octet-stream", "text/event-stream",
}

// renderContentType is ContentType.toString for the value of a Content-Type header.
// It returns false if the value is not well-formed.
func renderContentType(header string) (string, bool) {
	mediaType, params, err := mime.ParseMediaType(header)
	if err != nil || !strings.Contains(mediaType, "/") {
		return "", false
	}
	charset, hasCharset := params["charset"]
	delete(params, "charset")
	var sb strings.Builder
	sb.WriteString(mediaType)
	for _, key := range slices.Sorted(maps.Keys(params)) {
		sb.WriteString("; " + key + "=" + quoteUnlessToken(params[key]))
	}
	if hasCharset && !slices.Contains(fixedCharsetTypes, mediaType) {
		switch upper := strings.ToUpper(charset); upper {
		case "UTF8":
			charset = "UTF-8"
		case "UTF-8", "US-ASCII", "ISO-8859-1", "UTF-16", "UTF-16BE", "UTF-16LE":
			charset = upper
		}
		sb.WriteString("; charset=" + charset)
	}
	return sb.String(), true
}

func quoteUnlessToken(s string) string {
	isTokenChar := func(r rune) bool {
		return 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' || '0' <= r && r <= '9' || strings.ContainsRune("!#$%&'*+-.^_`|~", r)
	}
	if s != "" && !strings.ContainsFunc(s, func(r rune) bool { return !isTokenChar(r) }) {
		return s
	}
	return `"` + strings.NewReplacer(`\`, `\\`, `"`, `\"`).Replace(s) + `"`
}
