// The JSON reader of Gson: com.google.gson.stream.JsonReader, JsonTreeReader and JsonElement. The API is documented in
// API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"bytes"
	"fmt"
	"math"
	"math/big"
	"regexp"
	"strconv"
	"strings"
	"unicode/utf16"

	"gobra-direct/viper/rt"
)

// Classes of the exceptions that the reader and the codec throw. They are panics with a *rt.Throwable of that name.
const (
	malformedJson = "com.google.gson.stream.MalformedJsonException"
	eofException  = "java.io.EOFException"
	illegalState  = "java.lang.IllegalStateException"
	numberFormat  = "java.lang.NumberFormatException"
	nullPointer   = "java.lang.NullPointerException"
	jsonSyntax    = "com.google.gson.JsonSyntaxException"
	jsonParse     = "com.google.gson.JsonParseException"
)

func throw(class, message string) { panic(rt.NewThrowableOf(class, message)) }

// causedBy is new E(cause): its message is the text of the cause.
func causedBy(class string, cause error) *rt.Throwable {
	e := rt.NewThrowableOf(class, cause.Error())
	e.Cause = cause
	return e
}

func hasClass(e *rt.Throwable, classes []string) bool {
	for _, class := range classes {
		if e.Name == class {
			return true
		}
	}
	return false
}

// rethrowAsSyntax is catch (classes e) { throw new JsonSyntaxException(e); }. It must be deferred directly.
func rethrowAsSyntax(classes ...string) {
	r := recover()
	if r == nil {
		return
	}
	if e, ok := r.(*rt.Throwable); ok && hasClass(e, classes) {
		panic(causedBy(jsonSyntax, e))
	}
	panic(r)
}

type jsonToken string

const (
	tokenBeginArray  jsonToken = "BEGIN_ARRAY"
	tokenEndArray    jsonToken = "END_ARRAY"
	tokenBeginObject jsonToken = "BEGIN_OBJECT"
	tokenEndObject   jsonToken = "END_OBJECT"
	tokenName        jsonToken = "NAME"
	tokenString      jsonToken = "STRING"
	tokenNumber      jsonToken = "NUMBER"
	tokenBoolean     jsonToken = "BOOLEAN"
	tokenNull        jsonToken = "NULL"
	tokenEndDocument jsonToken = "END_DOCUMENT"
)

const (
	peekedNone = iota
	peekedBeginObject
	peekedEndObject
	peekedBeginArray
	peekedEndArray
	peekedTrue
	peekedFalse
	peekedNull
	peekedSingleQuoted
	peekedDoubleQuoted
	peekedUnquoted
	peekedBuffered
	peekedSingleQuotedName
	peekedDoubleQuotedName
	peekedUnquotedName
	peekedLong
	peekedNumber
	peekedEOF
)

const (
	scopeEmptyArray = iota
	scopeNonemptyArray
	scopeEmptyObject
	scopeDanglingName
	scopeNonemptyObject
	scopeEmptyDocument
	scopeNonemptyDocument
)

const (
	numberCharNone = iota
	numberCharSign
	numberCharDigit
	numberCharDecimal
	numberCharFractionDigit
	numberCharExpE
	numberCharExpSign
	numberCharExpDigit
)

// numberBufferSize is JsonReader.BUFFER_SIZE: a longer number is read as an unquoted string.
const numberBufferSize = 1024

// jsonReader is JsonReader on a text that is in memory. With tree it behaves like a JsonTreeReader on the element that
// the text denotes, which differs in the texts of exceptions and in the conversion of numbers.
type jsonReader struct {
	buffer     []uint16
	pos        int
	lineNumber int
	lineStart  int
	lenient    bool
	tree       bool

	peeked             int
	peekedLong         int64
	peekedNumberLength int
	peekedString       string

	stack       []int
	pathNames   []string
	pathIndices []int
	stackSize   int
}

func newJSONReader(buffer []uint16) *jsonReader {
	in := &jsonReader{buffer: buffer}
	if len(buffer) > 0 && buffer[0] == 0xfeff { // byte order mark
		in.pos++
		in.lineStart++
	}
	in.push(scopeEmptyDocument)
	return in
}

func newTreeReader(e *jsonElement) *jsonReader {
	in := newJSONReader(utf16.Encode([]rune(e.String())))
	in.lenient, in.tree = true, true
	return in
}

func (in *jsonReader) push(scope int) {
	if in.stackSize == len(in.stack) {
		in.stack = append(in.stack, 0)
		in.pathNames = append(in.pathNames, "")
		in.pathIndices = append(in.pathIndices, 0)
	}
	in.stack[in.stackSize] = scope
	in.stackSize++
}

func (in *jsonReader) peekCode() int {
	if in.peeked == peekedNone {
		return in.doPeek()
	}
	return in.peeked
}

// consumed marks a value as read.
func (in *jsonReader) consumed() {
	in.peeked = peekedNone
	in.pathIndices[in.stackSize-1]++
}

// unexpected throws for a token of another kind. The two readers name the expected kind differently.
func (in *jsonReader) unexpected(expected string, token jsonToken) {
	if in.tree {
		expected = string(token)
	}
	throw(illegalState, "Expected "+expected+" but was "+string(in.peek())+in.locationString())
}

func (in *jsonReader) beginArray() {
	if in.peekCode() != peekedBeginArray {
		in.unexpected("BEGIN_ARRAY", tokenBeginArray)
	}
	in.push(scopeEmptyArray)
	in.pathIndices[in.stackSize-1] = 0
	in.peeked = peekedNone
}

func (in *jsonReader) endArray() {
	if in.peekCode() != peekedEndArray {
		in.unexpected("END_ARRAY", tokenEndArray)
	}
	in.stackSize--
	in.consumed()
}

func (in *jsonReader) beginObject() {
	if in.peekCode() != peekedBeginObject {
		in.unexpected("BEGIN_OBJECT", tokenBeginObject)
	}
	in.push(scopeEmptyObject)
	in.peeked = peekedNone
}

func (in *jsonReader) endObject() {
	if in.peekCode() != peekedEndObject {
		in.unexpected("END_OBJECT", tokenEndObject)
	}
	in.stackSize--
	in.pathNames[in.stackSize] = ""
	in.consumed()
}

func (in *jsonReader) hasNext() bool {
	p := in.peekCode()
	return p != peekedEndObject && p != peekedEndArray && p != peekedEOF
}

func (in *jsonReader) peek() jsonToken {
	switch in.peekCode() {
	case peekedBeginObject:
		return tokenBeginObject
	case peekedEndObject:
		return tokenEndObject
	case peekedBeginArray:
		return tokenBeginArray
	case peekedEndArray:
		return tokenEndArray
	case peekedSingleQuotedName, peekedDoubleQuotedName, peekedUnquotedName:
		return tokenName
	case peekedTrue, peekedFalse:
		return tokenBoolean
	case peekedNull:
		return tokenNull
	case peekedSingleQuoted, peekedDoubleQuoted, peekedUnquoted, peekedBuffered:
		return tokenString
	case peekedLong, peekedNumber:
		return tokenNumber
	}
	return tokenEndDocument
}

func (in *jsonReader) found(peeked int) int {
	in.peeked = peeked
	return peeked
}

func (in *jsonReader) doPeek() int {
	peekStack := in.stack[in.stackSize-1]
	switch peekStack {
	case scopeEmptyArray:
		in.stack[in.stackSize-1] = scopeNonemptyArray
	case scopeNonemptyArray:
		// Look for a comma before the next element.
		switch in.nextNonWhitespace(true) {
		case ']':
			return in.found(peekedEndArray)
		case ';':
			in.checkLenient()
		case ',':
		default:
			in.syntaxError("Unterminated array")
		}
	case scopeEmptyObject, scopeNonemptyObject:
		in.stack[in.stackSize-1] = scopeDanglingName
		// Look for a comma before the next element.
		if peekStack == scopeNonemptyObject {
			switch in.nextNonWhitespace(true) {
			case '}':
				return in.found(peekedEndObject)
			case ';':
				in.checkLenient()
			case ',':
			default:
				in.syntaxError("Unterminated object")
			}
		}
		c := in.nextNonWhitespace(true)
		switch c {
		case '"':
			return in.found(peekedDoubleQuotedName)
		case '\'':
			in.checkLenient()
			return in.found(peekedSingleQuotedName)
		case '}':
			if peekStack == scopeNonemptyObject {
				in.syntaxError("Expected name")
			}
			return in.found(peekedEndObject)
		}
		in.checkLenient()
		in.pos-- // Don't consume the first character in an unquoted string.
		if !in.isLiteral(uint16(c)) {
			in.syntaxError("Expected name")
		}
		return in.found(peekedUnquotedName)
	case scopeDanglingName:
		in.stack[in.stackSize-1] = scopeNonemptyObject
		// Look for a colon before the value.
		switch in.nextNonWhitespace(true) {
		case ':':
		case '=':
			in.checkLenient()
			if in.pos < len(in.buffer) && in.buffer[in.pos] == '>' {
				in.pos++
			}
		default:
			in.syntaxError("Expected ':'")
		}
	case scopeEmptyDocument:
		if in.lenient {
			in.consumeNonExecutePrefix()
		}
		in.stack[in.stackSize-1] = scopeNonemptyDocument
	case scopeNonemptyDocument:
		if in.nextNonWhitespace(false) == -1 {
			return in.found(peekedEOF)
		}
		in.checkLenient()
		in.pos--
	}

	switch c := in.nextNonWhitespace(true); c {
	case ']', ';', ',':
		if c == ']' && peekStack == scopeEmptyArray {
			return in.found(peekedEndArray)
		}
		// In lenient mode, a 0-length literal in an array means 'null'.
		if peekStack != scopeEmptyArray && peekStack != scopeNonemptyArray {
			in.syntaxError("Unexpected value")
		}
		in.checkLenient()
		in.pos--
		return in.found(peekedNull)
	case '\'':
		in.checkLenient()
		return in.found(peekedSingleQuoted)
	case '"':
		return in.found(peekedDoubleQuoted)
	case '[':
		return in.found(peekedBeginArray)
	case '{':
		return in.found(peekedBeginObject)
	}
	in.pos-- // Don't consume the first character in a literal value.

	if result := in.peekKeyword(); result != peekedNone {
		return result
	}
	if result := in.peekNumber(); result != peekedNone {
		return result
	}
	if !in.isLiteral(in.buffer[in.pos]) {
		in.syntaxError("Expected value")
	}
	in.checkLenient()
	return in.found(peekedUnquoted)
}

func (in *jsonReader) peekKeyword() int {
	var keyword string
	var peeking int
	switch in.buffer[in.pos] {
	case 't', 'T':
		keyword, peeking = "true", peekedTrue
	case 'f', 'F':
		keyword, peeking = "false", peekedFalse
	case 'n', 'N':
		keyword, peeking = "null", peekedNull
	default:
		return peekedNone
	}
	for i := 1; i < len(keyword); i++ {
		if in.pos+i >= len(in.buffer) {
			return peekedNone
		}
		c := in.buffer[in.pos+i]
		if c != uint16(keyword[i]) && c != uint16(keyword[i]-'a'+'A') {
			return peekedNone
		}
	}
	end := in.pos + len(keyword)
	if end < len(in.buffer) && in.isLiteral(in.buffer[end]) {
		return peekedNone // Don't match trues, falsey or nullsoft!
	}
	in.pos = end
	return in.found(peeking)
}

func (in *jsonReader) peekNumber() int {
	var value int64 // Negative to accommodate the smallest long more easily.
	negative, fitsInLong := false, true
	last := numberCharNone
	i := 0
characters:
	for ; in.pos+i < len(in.buffer); i++ {
		if i == numberBufferSize {
			return peekedNone
		}
		c := in.buffer[in.pos+i]
		switch {
		case c == '-' && last == numberCharNone:
			negative = true
			last = numberCharSign
		case (c == '-' || c == '+') && last == numberCharExpE:
			last = numberCharExpSign
		case (c == 'e' || c == 'E') && (last == numberCharDigit || last == numberCharFractionDigit):
			last = numberCharExpE
		case c == '.' && last == numberCharDigit:
			last = numberCharDecimal
		case c == '-' || c == '+' || c == 'e' || c == 'E' || c == '.':
			return peekedNone
		case c < '0' || c > '9':
			if in.isLiteral(c) {
				return peekedNone
			}
			break characters
		case last == numberCharSign || last == numberCharNone:
			value = -int64(c - '0')
			last = numberCharDigit
		case last == numberCharDigit:
			if value == 0 {
				return peekedNone // Leading '0' prefix is not allowed (since it could be octal).
			}
			newValue := value*10 - int64(c-'0')
			fitsInLong = fitsInLong && (value > math.MinInt64/10 || value == math.MinInt64/10 && newValue < value)
			value = newValue
		case last == numberCharDecimal:
			last = numberCharFractionDigit
		case last == numberCharExpE || last == numberCharExpSign:
			last = numberCharExpDigit
		}
	}
	// Don't store -0 as long; user might want to read it as double -0.0
	if last == numberCharDigit && fitsInLong && (value != math.MinInt64 || negative) && (value != 0 || !negative) {
		if !negative {
			value = -value
		}
		in.peekedLong = value
		in.pos += i
		return in.found(peekedLong)
	}
	if last == numberCharDigit || last == numberCharFractionDigit || last == numberCharExpDigit {
		in.peekedNumberLength = i
		return in.found(peekedNumber)
	}
	return peekedNone
}

func (in *jsonReader) isLiteral(c uint16) bool {
	switch c {
	case '/', '\\', ';', '#', '=':
		in.checkLenient()
		return false
	case '{', '}', '[', ']', ':', ',', ' ', '\t', '\f', '\r', '\n':
		return false
	}
	return true
}

func (in *jsonReader) nextName() string {
	var result string
	switch in.peekCode() {
	case peekedUnquotedName:
		result = in.nextUnquotedValue()
	case peekedSingleQuotedName:
		result = in.nextQuotedValue('\'')
	case peekedDoubleQuotedName:
		result = in.nextQuotedValue('"')
	default:
		in.unexpected("a name", tokenName)
	}
	in.peeked = peekedNone
	in.pathNames[in.stackSize-1] = result
	return result
}

func (in *jsonReader) nextString() string {
	var result string
	switch in.peekCode() {
	case peekedUnquoted:
		result = in.nextUnquotedValue()
	case peekedSingleQuoted:
		result = in.nextQuotedValue('\'')
	case peekedDoubleQuoted:
		result = in.nextQuotedValue('"')
	case peekedBuffered:
		result = in.peekedString
		in.peekedString = ""
	case peekedLong:
		result = strconv.FormatInt(in.peekedLong, 10)
	case peekedNumber:
		result = in.numberText()
	default:
		in.unexpected("a string", tokenString)
	}
	in.consumed()
	return result
}

func (in *jsonReader) numberText() string {
	text := string(utf16.Decode(in.buffer[in.pos : in.pos+in.peekedNumberLength]))
	in.pos += in.peekedNumberLength
	return text
}

func (in *jsonReader) nextBoolean() bool {
	p := in.peekCode()
	if p != peekedTrue && p != peekedFalse {
		in.unexpected("a boolean", tokenBoolean)
	}
	in.consumed()
	return p == peekedTrue
}

func (in *jsonReader) nextNull() {
	if in.peekCode() != peekedNull {
		in.unexpected("null", tokenNull)
	}
	in.consumed()
}

// bufferScalar moves a number or string that is not a peekedLong to peekedString.
func (in *jsonReader) bufferScalar(expected string) {
	switch in.peekCode() {
	case peekedNumber:
		in.peekedString = in.numberText()
	case peekedSingleQuoted:
		in.peekedString = in.nextQuotedValue('\'')
	case peekedDoubleQuoted:
		in.peekedString = in.nextQuotedValue('"')
	case peekedUnquoted:
		in.peekedString = in.nextUnquotedValue()
	default:
		in.unexpected(expected, tokenNumber)
	}
	in.peeked = peekedBuffered
}

func (in *jsonReader) nextDouble() float64 {
	if in.peekCode() == peekedLong {
		in.consumed()
		return float64(in.peekedLong)
	}
	if in.peeked != peekedBuffered {
		in.bufferScalar("a double")
	}
	result := parseDouble(in.peekedString)
	if !in.lenient && (math.IsNaN(result) || math.IsInf(result, 0)) {
		throw(malformedJson, "JSON forbids NaN and infinities: "+rt.DoubleToString(result)+in.locationString())
	}
	in.peekedString = ""
	in.consumed()
	return result
}

func (in *jsonReader) nextLong() int64 { return in.nextInteger("a long", 64) }
func (in *jsonReader) nextInt() int    { return int(in.nextInteger("an int", 32)) }

func (in *jsonReader) nextInteger(expected string, bits int) int64 {
	p := in.peekCode()
	if p == peekedLong {
		result := in.peekedLong
		if bits == 32 && result != int64(int32(result)) {
			if !in.tree { // Make sure no precision was lost casting to 'int'.
				throw(numberFormat, fmt.Sprintf("Expected %s but was %d%s", expected, result, in.locationString()))
			}
			result = int64(int32(result))
		}
		in.consumed()
		return result
	}
	in.bufferScalar(expected)
	text := in.peekedString
	if in.tree {
		return in.treeInteger(text, p == peekedNumber, bits)
	}
	result, err := strconv.ParseInt(text, 10, bits)
	if p == peekedNumber || err != nil {
		asDouble := parseDouble(text)
		limit := math.Ldexp(1, bits-1)
		switch {
		case asDouble != math.Trunc(asDouble) || asDouble < -limit || asDouble > limit || bits == 32 && asDouble == limit:
			// NaN is not equal to itself. Make sure no precision was lost by the cast.
			throw(numberFormat, "Expected "+expected+" but was "+text+in.locationString())
		case asDouble == limit:
			result = math.MaxInt64 // the cast to long saturates
		default:
			result = int64(asDouble)
		}
	}
	in.peekedString = ""
	in.consumed()
	return result
}

// treeInteger is JsonPrimitive.getAsInt or getAsLong: a number is truncated and a string must be an integer.
func (in *jsonReader) treeInteger(text string, number bool, bits int) int64 {
	var result int64
	if number {
		if f, _, err := big.ParseFloat(text, 10, 4096, big.ToZero); err == nil && !f.IsInf() && f.MantExp(nil) < 4096 {
			integer, _ := f.Int(nil)
			result = int64(new(big.Int).And(integer, new(big.Int).SetUint64(math.MaxUint64)).Uint64())
		}
	} else {
		n, err := strconv.ParseInt(text, 10, bits)
		if err != nil {
			throw(numberFormat, "For input string: \""+text+"\"")
		}
		result = n
	}
	if bits == 32 {
		result = int64(int32(result))
	}
	in.peekedString = ""
	in.consumed()
	return result
}

var (
	javaDecimal = regexp.MustCompile(`^[+-]?([0-9]+\.?[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?[fFdD]?$`)
	javaHex     = regexp.MustCompile(`^[+-]?0[xX]([0-9a-fA-F]+\.?|[0-9a-fA-F]*\.[0-9a-fA-F]+)[pP][+-]?[0-9]+[fFdD]?$`)
)

// javaTrim is String.trim.
func javaTrim(text string) string {
	return strings.TrimFunc(text, func(c rune) bool { return c <= ' ' })
}

// parseDouble is Double.parseDouble.
func parseDouble(text string) float64 {
	text = javaTrim(text)
	switch text {
	case "":
		throw(numberFormat, "empty String")
	case "NaN", "+NaN", "-NaN":
		return math.NaN()
	case "Infinity", "+Infinity":
		return math.Inf(1)
	case "-Infinity":
		return math.Inf(-1)
	}
	if !javaDecimal.MatchString(text) && !javaHex.MatchString(text) {
		throw(numberFormat, "For input string: \""+text+"\"")
	}
	if strings.ContainsAny(text[len(text)-1:], "fFdD") {
		text = text[:len(text)-1]
	}
	result, _ := strconv.ParseFloat(text, 64) // out of range is an infinity, as in Java
	return result
}

func (in *jsonReader) nextQuotedValue(quote uint16) string {
	var value []uint16
	for in.pos < len(in.buffer) {
		c := in.buffer[in.pos]
		in.pos++
		switch c {
		case quote:
			return string(utf16.Decode(value))
		case '\\':
			value = append(value, in.readEscapeCharacter())
			continue
		case '\n':
			in.lineNumber++
			in.lineStart = in.pos
		}
		value = append(value, c)
	}
	in.syntaxError("Unterminated string")
	return ""
}

func (in *jsonReader) nextUnquotedValue() string {
	start := in.pos
	for in.pos < len(in.buffer) && in.isLiteral(in.buffer[in.pos]) {
		in.pos++
	}
	return string(utf16.Decode(in.buffer[start:in.pos]))
}

func (in *jsonReader) skipValue() {
	count := 0
	for {
		switch in.peekCode() {
		case peekedBeginArray:
			in.push(scopeEmptyArray)
			count++
		case peekedBeginObject:
			in.push(scopeEmptyObject)
			count++
		case peekedEndArray:
			in.stackSize--
			count--
		case peekedEndObject:
			if count == 0 {
				in.pathNames[in.stackSize-1] = ""
			}
			in.stackSize--
			count--
		case peekedUnquoted:
			in.nextUnquotedValue()
		case peekedSingleQuoted:
			in.nextQuotedValue('\'')
		case peekedDoubleQuoted:
			in.nextQuotedValue('"')
		case peekedUnquotedName:
			in.nextUnquotedValue()
			in.skippedName(count)
		case peekedSingleQuotedName:
			in.nextQuotedValue('\'')
			in.skippedName(count)
		case peekedDoubleQuotedName:
			in.nextQuotedValue('"')
			in.skippedName(count)
		case peekedNumber:
			in.pos += in.peekedNumberLength
		case peekedEOF:
			return
		}
		in.peeked = peekedNone
		if count <= 0 {
			in.pathIndices[in.stackSize-1]++
			return
		}
	}
}

func (in *jsonReader) skippedName(count int) {
	if count == 0 {
		in.pathNames[in.stackSize-1] = "<skipped>"
	}
}

// nextNonWhitespace consumes and returns the next character that is neither whitespace nor part of a comment.
func (in *jsonReader) nextNonWhitespace(throwOnEOF bool) int {
	for in.pos < len(in.buffer) {
		c := in.buffer[in.pos]
		in.pos++
		switch c {
		case '\n':
			in.lineNumber++
			in.lineStart = in.pos
		case ' ', '\r', '\t':
		case '/':
			if in.pos == len(in.buffer) {
				return int(c)
			}
			in.checkLenient()
			switch in.buffer[in.pos] {
			case '*':
				in.pos++
				in.skipComment()
			case '/':
				in.pos++
				in.skipToEndOfLine()
			default:
				return int(c)
			}
		case '#':
			in.checkLenient()
			in.skipToEndOfLine()
		default:
			return int(c)
		}
	}
	if throwOnEOF {
		throw(eofException, "End of input"+in.locationString())
	}
	return -1
}

func (in *jsonReader) checkLenient() {
	if !in.lenient {
		in.syntaxError("Use JsonReader.setLenient(true) to accept malformed JSON")
	}
}

func (in *jsonReader) skipToEndOfLine() {
	for in.pos < len(in.buffer) {
		c := in.buffer[in.pos]
		in.pos++
		if c == '\n' {
			in.lineNumber++
			in.lineStart = in.pos
			return
		}
		if c == '\r' {
			return
		}
	}
}

// skipComment consumes the rest of a C-style comment.
func (in *jsonReader) skipComment() {
	for ; in.pos+2 <= len(in.buffer); in.pos++ {
		if in.buffer[in.pos] == '\n' {
			in.lineNumber++
			in.lineStart = in.pos + 1
		} else if in.buffer[in.pos] == '*' && in.buffer[in.pos+1] == '/' {
			in.pos += 2
			return
		}
	}
	in.syntaxError("Unterminated comment")
}

func (in *jsonReader) locationString() string {
	path := " path " + in.path()
	if in.tree {
		return " at" + path
	}
	return fmt.Sprintf(" at line %d column %d%s", in.lineNumber+1, in.pos-in.lineStart+1, path)
}

func (in *jsonReader) path() string {
	var result strings.Builder
	result.WriteByte('$')
	for i := 0; i < in.stackSize; i++ {
		switch in.stack[i] {
		case scopeEmptyArray, scopeNonemptyArray:
			result.WriteString("[" + strconv.Itoa(in.pathIndices[i]) + "]")
		case scopeEmptyObject, scopeDanglingName, scopeNonemptyObject:
			result.WriteString("." + in.pathNames[i])
		}
	}
	return result.String()
}

func (in *jsonReader) readEscapeCharacter() uint16 {
	if in.pos == len(in.buffer) {
		in.syntaxError("Unterminated escape sequence")
	}
	escaped := in.buffer[in.pos]
	in.pos++
	switch escaped {
	case 'u':
		if in.pos+4 > len(in.buffer) {
			in.syntaxError("Unterminated escape sequence")
		}
		digits := in.buffer[in.pos : in.pos+4]
		var result uint16
		for _, c := range digits {
			result <<= 4
			switch {
			case c >= '0' && c <= '9':
				result += c - '0'
			case c >= 'a' && c <= 'f':
				result += c - 'a' + 10
			case c >= 'A' && c <= 'F':
				result += c - 'A' + 10
			default:
				throw(numberFormat, "\\u"+string(utf16.Decode(digits)))
			}
		}
		in.pos += 4
		return result
	case 't':
		return '\t'
	case 'b':
		return '\b'
	case 'n':
		return '\n'
	case 'r':
		return '\r'
	case 'f':
		return '\f'
	case '\n':
		in.lineNumber++
		in.lineStart = in.pos
	case '\'', '"', '\\', '/':
	default:
		in.syntaxError("Invalid escape sequence")
	}
	return escaped
}

func (in *jsonReader) syntaxError(message string) { throw(malformedJson, message+in.locationString()) }

// consumeNonExecutePrefix skips the security token )]}'\n.
func (in *jsonReader) consumeNonExecutePrefix() {
	in.nextNonWhitespace(true)
	in.pos--
	const prefix = ")]}'\n"
	if in.pos+len(prefix) > len(in.buffer) {
		return
	}
	for i := 0; i < len(prefix); i++ {
		if in.buffer[in.pos+i] != uint16(prefix[i]) {
			return
		}
	}
	in.pos += len(prefix)
}

// jsonElement is a JsonElement. The text is that of a string, a number or a boolean.
type jsonElement struct {
	kind    jsonToken
	text    string
	items   []*jsonElement
	members []jsonMember
}

type jsonMember struct {
	name  string
	value *jsonElement
}

// String is JsonElement.toString: the JSON text with nulls and without HTML escapes.
func (e *jsonElement) String() string {
	var out bytes.Buffer
	e.write(&out, elementStyle{nulls: true})
	return out.String()
}

// add is JsonObject.add: a repeated name keeps its place and gets the new value.
func (e *jsonElement) add(name string, value *jsonElement) {
	for i := range e.members {
		if e.members[i].name == name {
			e.members[i].value = value
			return
		}
	}
	e.members = append(e.members, jsonMember{name: name, value: value})
}

// readElement is TypeAdapters.JSON_ELEMENT.read.
func (in *jsonReader) readElement() *jsonElement {
	token := in.peek()
	e := &jsonElement{kind: token}
	switch token {
	case tokenString, tokenNumber:
		e.text = in.nextString()
	case tokenBoolean:
		e.text = strconv.FormatBool(in.nextBoolean())
	case tokenNull:
		in.nextNull()
	case tokenBeginArray:
		in.beginArray()
		for in.hasNext() {
			e.items = append(e.items, in.readElement())
		}
		in.endArray()
	case tokenBeginObject:
		in.beginObject()
		for in.hasNext() {
			name := in.nextName()
			e.add(name, in.readElement())
		}
		in.endObject()
	default:
		throw(illegalState, "Unexpected token: "+string(token))
	}
	return e
}

// parseElement is JsonParser.parseReader.
func parseElement(in *jsonReader) (e *jsonElement) {
	lenient := in.lenient
	in.lenient = true
	empty := true
	defer func() {
		in.lenient = lenient
		r := recover()
		if r == nil {
			return
		}
		if t, ok := r.(*rt.Throwable); ok {
			if t.Name == eofException && empty {
				e = &jsonElement{kind: tokenNull}
				return
			}
			if hasClass(t, []string{eofException, malformedJson, numberFormat}) {
				panic(causedBy(jsonSyntax, t))
			}
		}
		panic(r)
	}()
	in.peek()
	empty = false
	return in.readElement()
}

// elementStyle selects the settings of the JsonWriter: serializeNulls, htmlSafe and the indent of pretty printing.
type elementStyle struct {
	nulls, html, pretty bool
	depth               int
}

func (s elementStyle) newLine(out *bytes.Buffer) {
	if s.pretty {
		out.WriteByte('\n')
		out.WriteString(strings.Repeat("  ", s.depth))
	}
}

func (e *jsonElement) write(out *bytes.Buffer, style elementStyle) {
	inner := style
	inner.depth++
	switch e.kind {
	case tokenString:
		writeJSONString(out, e.text, style.html)
	case tokenNumber, tokenBoolean:
		out.WriteString(e.text)
	case tokenBeginArray:
		out.WriteByte('[')
		for i, item := range e.items {
			if i > 0 {
				out.WriteByte(',')
			}
			inner.newLine(out)
			item.write(out, inner)
		}
		if len(e.items) > 0 {
			style.newLine(out)
		}
		out.WriteByte(']')
	case tokenBeginObject:
		out.WriteByte('{')
		first := true
		for _, m := range e.members {
			if m.value.kind == tokenNull && !style.nulls {
				continue
			}
			if !first {
				out.WriteByte(',')
			}
			first = false
			inner.newLine(out)
			writeJSONString(out, m.name, style.html)
			out.WriteByte(':')
			if style.pretty {
				out.WriteByte(' ')
			}
			m.value.write(out, inner)
		}
		if !first {
			style.newLine(out)
		}
		out.WriteByte('}')
	default:
		out.WriteString("null")
	}
}

// writeJSONString is JsonWriter.string. Gson escapes for HTML by default.
func writeJSONString(out *bytes.Buffer, text string, html bool) {
	out.WriteByte('"')
	for _, c := range text {
		switch {
		case c == '"' || c == '\\':
			out.WriteByte('\\')
			out.WriteRune(c)
		case c == '\t':
			out.WriteString(`\t`)
		case c == '\b':
			out.WriteString(`\b`)
		case c == '\n':
			out.WriteString(`\n`)
		case c == '\r':
			out.WriteString(`\r`)
		case c == '\f':
			out.WriteString(`\f`)
		case c < ' ' || c == '\u2028' || c == '\u2029' || html && strings.ContainsRune("<>&='", c):
			fmt.Fprintf(out, `\u%04x`, c)
		default:
			out.WriteRune(c)
		}
	}
	out.WriteByte('"')
}
