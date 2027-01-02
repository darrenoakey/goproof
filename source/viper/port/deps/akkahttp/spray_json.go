// Source: deps akkahttp (library stand-in, not a Viper source file)

package akkahttp

import (
	"cmp"
	"fmt"
	"math/bits"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"unicode/utf16"
	"unicode/utf8"

	"gobra-direct/viper/rt"
)

// A JsValue is a plain Go value: nil is JsNull, a map with string keys is JsObject(members: _*),
// *JsMapObject is JsObject(map), a slice is a JsArray, and strings, integers and booleans
// are JsString, JsNumber and JsBoolean.

// jsNumber is a parsed JsNumber, as printed by BigDecimal.toString.
type jsNumber string

// JsMapObject is JsObject(fields) for an existing immutable Map, whose iteration order is kept.
// JsObject(members: _*) builds a TreeMap instead and is therefore sorted by field name.
type JsMapObject struct{ fields []rt.Tuple2[string, any] }

// NewJsMapObject takes the entries of the Map in insertion order; the names are distinct.
func NewJsMapObject(fields []rt.Tuple2[string, any]) *JsMapObject {
	if len(fields) <= 4 { // Map1 to Map4
		return &JsMapObject{fields}
	}
	return &JsMapObject{hashMapOrder(fields, 0)}
}

// hashMapOrder is the iteration order of immutable.HashMap: a node of the trie yields the entries
// that are alone in their slot first, followed by its subnodes, both in the order of the slots.
func hashMapOrder(fields []rt.Tuple2[string, any], shift uint) []rt.Tuple2[string, any] {
	if len(fields) < 2 || shift >= 32 { // a HashCollisionMapNode keeps the insertion order
		return fields
	}
	var slots [32][]rt.Tuple2[string, any]
	for _, field := range fields {
		i := hashMapHash(field.F1) >> shift & 31
		slots[i] = append(slots[i], field)
	}
	ordered := make([]rt.Tuple2[string, any], 0, len(fields))
	for _, slot := range slots {
		if len(slot) == 1 {
			ordered = append(ordered, slot[0])
		}
	}
	for _, slot := range slots {
		if len(slot) > 1 {
			ordered = append(ordered, hashMapOrder(slot, shift+5)...)
		}
	}
	return ordered
}

// hashMapHash is scala.collection.Hashing.improve(s.hashCode).
func hashMapHash(s string) uint32 {
	var h uint32
	for _, c := range utf16.Encode([]rune(s)) {
		h = 31*h + uint32(c)
	}
	h += ^(h << 9)
	h ^= h >> 14
	h += h << 4
	return h ^ h>>10
}

// compareStrings is String.compareTo. The order of the UTF-8 encodings differs from it
// only for characters outside of the Basic Multilingual Plane.
func compareStrings(a, b string) int {
	supplementary := func(r rune) bool { return r > 0xFFFF }
	if !strings.ContainsFunc(a, supplementary) && !strings.ContainsFunc(b, supplementary) {
		return cmp.Compare(a, b)
	}
	return slices.Compare(utf16.Encode([]rune(a)), utf16.Encode([]rune(b)))
}

// CompactPrint is value.compactPrint.
func CompactPrint(value any) string {
	var sb strings.Builder
	printValue(&sb, value)
	return sb.String()
}

func printValue(sb *strings.Builder, value any) {
	switch x := value.(type) {
	case nil:
		sb.WriteString("null")
		return
	case string:
		printString(sb, x)
		return
	case bool:
		sb.WriteString(strconv.FormatBool(x))
		return
	case jsNumber:
		sb.WriteString(string(x))
		return
	case *JsMapObject:
		printObject(sb, x.fields)
		return
	}
	switch v := reflect.ValueOf(value); v.Kind() {
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		sb.WriteString(strconv.FormatInt(v.Int(), 10))
	case reflect.String:
		printString(sb, v.String())
	case reflect.Slice:
		sb.WriteByte('[')
		for i := range v.Len() {
			if i > 0 {
				sb.WriteByte(',')
			}
			printValue(sb, v.Index(i).Interface())
		}
		sb.WriteByte(']')
	case reflect.Map:
		fields := make([]rt.Tuple2[string, any], 0, v.Len())
		for _, key := range v.MapKeys() {
			fields = append(fields, rt.T2(key.String(), v.MapIndex(key).Interface()))
		}
		slices.SortFunc(fields, func(a, b rt.Tuple2[string, any]) int { return compareStrings(a.F1, b.F1) })
		printObject(sb, fields)
	default:
		panic(rt.NewIllegalStateException(fmt.Sprintf("%T is not a JsValue", value)))
	}
}

func printObject(sb *strings.Builder, fields []rt.Tuple2[string, any]) {
	sb.WriteByte('{')
	for i, field := range fields {
		if i > 0 {
			sb.WriteByte(',')
		}
		printString(sb, field.F1)
		sb.WriteByte(':')
		printValue(sb, field.F2)
	}
	sb.WriteByte('}')
}

// printString escapes only the double quote, the backslash and the characters below U+0020.
func printString(sb *strings.Builder, s string) {
	s = strings.ToValidUTF8(s, "\uFFFD")
	sb.WriteByte('"')
	for i := 0; i < len(s); i++ {
		switch c := s[i]; {
		case c == '"' || c == '\\':
			sb.WriteByte('\\')
			sb.WriteByte(c)
		case c >= ' ':
			sb.WriteByte(c)
		case c == '\b':
			sb.WriteString(`\b`)
		case c == '\f':
			sb.WriteString(`\f`)
		case c == '\n':
			sb.WriteString(`\n`)
		case c == '\r':
			sb.WriteString(`\r`)
		case c == '\t':
			sb.WriteString(`\t`)
		default:
			fmt.Fprintf(sb, `\u%04x`, c)
		}
	}
	sb.WriteByte('"')
}

// --- JsonParser ---

const (
	endOfInput          = 0xFFFF
	errorChar           = 0xFFFD
	maxDepth            = 1000
	maxNumberCharacters = 100
)

// jsonParser is spray.json.JsonParser. Characters are UTF-16 code units, as in Java.
type jsonParser struct {
	input  []byte
	cursor int
	char   uint16
	low    uint16 // the second half of a surrogate pair that is not yet delivered, or 0
	sb     []uint16
}

// parseJson is JsonParser(input). The error is a JsonParser.ParsingException.
func parseJson(input []byte) (any, error) {
	return rt.Try(func() any {
		p := &jsonParser{input: input, cursor: -1}
		p.advance()
		p.skipSpace()
		value := p.value(maxDepth)
		p.require(endOfInput)
		return value
	})
}

func newParsingException(summary, detail string) *rt.RuntimeException {
	return &rt.RuntimeException{Throwable: rt.NewThrowable("spray.json.JsonParser$ParsingException", summary+":"+detail)}
}

func (p *jsonParser) value(remainingNesting int) any {
	if remainingNesting == 0 {
		panic(newParsingException("JSON input nested too deeply",
			fmt.Sprintf("JSON input was nested more deeply than the configured limit of maxNesting = %d", maxDepth)))
	}
	switch c := p.char; {
	case c == 'f':
		p.literal("false")
		return false
	case c == 'n':
		p.literal("null")
		return nil
	case c == 't':
		p.literal("true")
		return true
	case c == '{':
		p.advance()
		return p.object(remainingNesting)
	case c == '[':
		p.advance()
		return p.array(remainingNesting)
	case '0' <= c && c <= '9' || c == '-':
		return p.number()
	case c == '"':
		return p.string()
	default:
		p.fail("JSON Value", p.cursor)
		return nil
	}
}

func (p *jsonParser) literal(word string) {
	mark := p.cursor
	for _, c := range word {
		if !p.accept(uint16(c)) {
			p.fail("JSON Value", mark)
		}
	}
	p.skipSpace()
}

func (p *jsonParser) object(remainingNesting int) any {
	p.skipSpace()
	members := map[string]any{}
	if p.char == '}' {
		p.advance()
	} else {
		for more := true; more; more = p.acceptSpaced(',') {
			key := p.string()
			p.require(':')
			p.skipSpace()
			members[key] = p.value(remainingNesting - 1)
		}
		p.require('}')
	}
	p.skipSpace()
	return members
}

func (p *jsonParser) array(remainingNesting int) any {
	p.skipSpace()
	elements := []any{}
	if p.char == ']' {
		p.advance()
	} else {
		for more := true; more; more = p.acceptSpaced(',') {
			elements = append(elements, p.value(remainingNesting-1))
		}
		p.require(']')
	}
	p.skipSpace()
	return elements
}

func (p *jsonParser) number() any {
	start := p.cursor
	p.accept('-')
	if !p.accept('0') {
		p.digits()
	}
	if p.accept('.') {
		p.digits()
	}
	if p.accept('e') || p.accept('E') {
		if !p.accept('-') {
			p.accept('+')
		}
		p.digits()
	}
	text := string(p.input[start:p.cursor])
	if len(text) > maxNumberCharacters {
		panic(newParsingException("Number too long", fmt.Sprintf("The number starting with '%s' had "+
			"%d characters which is more than the allowed limit maxNumberCharacters = %d. If this is legit input "+
			"consider increasing the limit.", text[:20], len(text), maxNumberCharacters)))
	}
	p.skipSpace()
	return newJsNumber(text)
}

// newJsNumber is JsNumber(text). An exponent outside of the range of Int is a NumberFormatException.
func newJsNumber(text string) jsNumber {
	mantissa, exponent := text, int64(0)
	if i := strings.IndexAny(text, "eE"); i >= 0 {
		var err error
		if exponent, err = strconv.ParseInt(text[i+1:], 10, 32); err != nil {
			panic(rt.NewIllegalArgumentException("Too many nonzero exponent digits."))
		}
		mantissa = text[:i]
	}
	mantissa, negative := strings.CutPrefix(mantissa, "-")
	integer, fraction, _ := strings.Cut(mantissa, ".")
	scale := int64(len(fraction)) - exponent
	digits := strings.TrimLeft(integer+fraction, "0")
	sign := ""
	if digits == "" {
		digits = "0"
	} else if negative {
		sign = "-"
	}
	n := int64(len(digits))
	adjusted := n - 1 - scale
	switch {
	case scale == 0:
		return jsNumber(sign + digits)
	case scale > 0 && adjusted >= -6:
		if n <= scale {
			digits = strings.Repeat("0", int(scale-n+1)) + digits
			n = scale + 1
		}
		return jsNumber(sign + digits[:n-scale] + "." + digits[n-scale:])
	}
	if n > 1 {
		digits = digits[:1] + "." + digits[1:]
	}
	if adjusted != 0 {
		digits += fmt.Sprintf("E%+d", adjusted)
	}
	return jsNumber(sign + digits)
}

func (p *jsonParser) digits() {
	if p.char < '0' || p.char > '9' {
		p.fail("DIGIT", p.cursor)
	}
	for '0' <= p.char && p.char <= '9' {
		p.advance()
	}
}

func (p *jsonParser) string() string {
	if p.char != '"' {
		p.fail(`'"'`, p.cursor)
	}
	p.char = p.nextUtf8Char()
	p.sb = p.sb[:0]
	for p.stringChar() {
		p.char = p.nextUtf8Char()
	}
	p.require('"')
	p.skipSpace()
	return string(utf16.Decode(p.sb))
}

// stringChar appends the current character of a string. It returns false at the end of the string.
func (p *jsonParser) stringChar() bool {
	c := p.char
	switch {
	case c == '"' || c == endOfInput || c < ' ':
		return false
	case c != '\\':
		p.sb = append(p.sb, c)
		return true
	}
	p.advance()
	switch p.char {
	case '"', '/', '\\':
		c = p.char
	case 'b':
		c = '\b'
	case 'f':
		c = '\f'
	case 'n':
		c = '\n'
	case 'r':
		c = '\r'
	case 't':
		c = '\t'
	case 'u':
		c = 0
		for range 4 {
			p.advance()
			c = c<<4 + p.hexValue()
		}
	default:
		p.fail("JSON escape sequence", p.cursor)
	}
	p.sb = append(p.sb, c)
	return true
}

func (p *jsonParser) hexValue() uint16 {
	switch c := p.char; {
	case '0' <= c && c <= '9':
		return c - '0'
	case 'a' <= c && c <= 'f':
		return c - 'a' + 10
	case 'A' <= c && c <= 'F':
		return c - 'A' + 10
	default:
		p.fail("hex digit", p.cursor)
		return 0
	}
}

func (p *jsonParser) skipSpace() {
	for p.char == ' ' || p.char == '\n' || p.char == '\r' || p.char == '\t' {
		p.advance()
	}
}

func (p *jsonParser) accept(c uint16) bool {
	if p.char != c {
		return false
	}
	p.advance()
	return true
}

func (p *jsonParser) acceptSpaced(c uint16) bool {
	if !p.accept(c) {
		return false
	}
	p.skipSpace()
	return true
}

func (p *jsonParser) require(c uint16) {
	if !p.accept(c) {
		target := "end-of-input"
		if c != endOfInput {
			target = "'" + string(rune(c)) + "'"
		}
		p.fail(target, p.cursor)
	}
}

// advance reads a character that is required to be ASCII, so it is not decoded.
func (p *jsonParser) advance() {
	p.cursor++
	p.char = endOfInput
	if p.cursor < len(p.input) {
		p.char = uint16(p.input[p.cursor])
	}
}

func (p *jsonParser) nextUtf8Char() uint16 {
	if low := p.low; low != 0 {
		p.low = 0
		return low
	}
	p.cursor++
	if p.cursor >= len(p.input) {
		return endOfInput
	}
	first := p.input[p.cursor]
	if first < utf8.RuneSelf {
		return uint16(first)
	}
	size := bits.LeadingZeros8(^first) // the number of leading ones
	if size < 2 || size > 4 {
		return errorChar
	}
	start := p.cursor
	p.cursor = min(start+size-1, len(p.input))
	r, n := utf8.DecodeRune(p.input[start:min(start+size, len(p.input))])
	switch {
	case n != size:
		return errorChar
	case r > 0xFFFF:
		high, low := utf16.EncodeRune(r)
		p.low = uint16(low)
		return uint16(high)
	default:
		return uint16(r)
	}
}

func isISOControl(c uint16) bool { return c < ' ' || 0x7F <= c && c <= 0x9F }

// fail reports that target was expected at index instead of the current character.
func (p *jsonParser) fail(target string, index int) {
	unexpected := "end-of-input"
	if c := p.char; c != endOfInput {
		text := string(utf16.Decode([]uint16{c}))
		if isISOControl(c) {
			text = fmt.Sprintf(`\u%04x`, c)
		}
		unexpected = "character '" + text + "'"
	}
	line, column, text := p.line(index)
	panic(newParsingException(
		fmt.Sprintf("Unexpected %s at input index %d (line %d, position %d), expected %s", unexpected, index, line, column, target),
		"\n"+text+"\n"+strings.Repeat(" ", max(column-1, 0))+"^\n"))
}

// line is getLine(index), with control characters replaced. As in the library, characters
// are counted here, whereas index counts bytes.
func (p *jsonParser) line(index int) (line, column int, text string) {
	reader := &jsonParser{input: p.input, cursor: -1}
	var sb []uint16
	line = 1
	lineStart := 0
	for i := 0; ; i++ {
		c := reader.nextUtf8Char()
		switch {
		case c == '\n' && index > i:
			sb = sb[:0]
			lineStart = i + 1
			line++
		case c == '\n' || c == endOfInput:
			return line, index - lineStart + 1, string(utf16.Decode(sb))
		case isISOControl(c):
			sb = append(sb, '?')
		default:
			sb = append(sb, c)
		}
	}
}
