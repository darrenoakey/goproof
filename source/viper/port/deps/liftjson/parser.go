// Stand-in for lift-json 3.5.0: JsonParser, translated from its source. The parser is lenient, and which malformed
// inputs it accepts, how it reads them and what its messages say follows from the order of its steps.
//
// Source: deps liftjson (library stand-in, not a Viper source file)

package liftjson

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"unicode/utf16"

	"gobra-direct/viper/rt"
)

// ParseException is JsonParser.ParseException.
type ParseException struct{ rt.Exception }

func newParseException(msg string, cause error) *ParseException {
	t := rt.NewThrowable("net.liftweb.json.JsonParser$ParseException", msg)
	t.Cause = cause
	return &ParseException{rt.Exception{Throwable: t}}
}

// parse is JsonParser.parse. Fields keep their order and duplicates. Input that ends before the outermost
// value is complete, such as blank input, is JNothing.
func parse(s string) JValue {
	value, thrown := rt.Try(func() JValue { return parseTree(newParser(s)) })
	if thrown == nil {
		return value
	}
	if _, ok := thrown.(*ParseException); ok {
		panic(thrown)
	}
	panic(newParseException("parsing failed", thrown))
}

// --- astParser ---

// intermediateObject and intermediateArray are IntermediateJObject and IntermediateJArray, the values still open.
type intermediateObject struct{ fields []*JField }
type intermediateArray struct{ bits []JValue }

// valueStack is ValStack. Its elements are *intermediateObject, *intermediateArray, *JField (a field without value)
// or JValue (a value that is not part of an object or array).
type valueStack struct {
	parser *parser
	stack  []any
}

func (v *valueStack) push(x any) { v.stack = append(v.stack, x) }

// peek is peekAny; nil stands for an empty stack.
func (v *valueStack) peek() any {
	if len(v.stack) == 0 {
		return nil
	}
	return v.stack[len(v.stack)-1]
}

// pop is popAny; nil stands for an empty stack.
func (v *valueStack) pop() any {
	x := v.peek()
	if x != nil {
		v.stack = v.stack[:len(v.stack)-1]
	}
	return x
}

// peekObject is peek(classOf[IntermediateJObject]).
func (v *valueStack) peekObject() *intermediateObject {
	x := v.peek()
	if x == nil {
		panic(v.parser.failure("expected object or array", nil))
	}
	object, ok := x.(*intermediateObject)
	if !ok {
		panic(rt.NewClassCastException(describe(x) + " cannot be cast to IntermediateJObject"))
	}
	return object
}

// toJValue finishes an object or array.
func (v *valueStack) toJValue(x any) JValue {
	switch x := x.(type) {
	case JValue:
		return x
	case *intermediateObject:
		return NewJObject(x.fields)
	case *intermediateArray:
		return NewJArray(x.bits)
	}
	panic(v.parser.failure("unexpected field "+describe(x), nil))
}

// describe is the toString of an element of the stack.
func describe(x any) string {
	switch x := x.(type) {
	case *intermediateObject:
		return "IntermediateJObject(ListBuffer(" + strings.Join(rt.Map1(x.fields, func(f *JField) string { return rt.Str(f) }), ", ") + "))"
	case *intermediateArray:
		return "IntermediateJArray(ListBuffer(" + strings.Join(rt.Map1(x.bits, func(b JValue) string { return rt.Str(b) }), ", ") + "))"
	}
	return rt.Str(x)
}

func parseTree(p *parser) JValue {
	values := &valueStack{parser: p}
	var root JValue = JNothing

	// At the end of an object, if we're looking at an intermediate form of an
	// object or array, gather up all their component parts and create the final
	// object or array.
	closeBlock := func(v any) {
		switch top := values.peek().(type) {
		case nil:
			root = values.toJValue(v)
		case *JField:
			values.pop()
			object := values.peekObject()
			object.fields = append(object.fields, NewJField(top.name, values.toJValue(v)))
		case *intermediateObject:
			// lift-json casts the open object to a field here
			panic(rt.NewClassCastException("IntermediateJObject cannot be cast to JField"))
		case *intermediateArray:
			top.bits = append(top.bits, values.toJValue(v))
		default:
			panic(p.failure("expected field, array or object but got "+describe(top), nil))
		}
	}

	newValue := func(v JValue) {
		switch top := values.peek().(type) {
		case nil:
			values.push(v)
			root = v
		case *JField:
			values.pop()
			object := values.peekObject()
			object.fields = append(object.fields, NewJField(top.name, v))
		case *intermediateArray:
			top.bits = append(top.bits, v)
		default:
			panic(p.failure("expected field or array but got "+describe(top), nil))
		}
	}

	for {
		switch t := p.nextToken(); t.kind {
		case tokenOpenObj:
			values.push(&intermediateObject{})
		case tokenFieldStart:
			values.push(NewJField(t.name, nil))
		case tokenValue:
			newValue(t.value)
		case tokenOpenArr:
			values.push(&intermediateArray{})
		case tokenCloseObj, tokenCloseArr:
			closeBlock(values.pop())
		case tokenEnd:
			return root
		}
	}
}

// --- Parser ---

type tokenKind int

const (
	tokenOpenObj tokenKind = iota
	tokenCloseObj
	tokenFieldStart
	tokenEnd
	// tokenValue stands for StringVal, IntVal, DoubleVal, BoolVal and NullVal.
	tokenValue
	tokenOpenArr
	tokenCloseArr
)

type token struct {
	kind  tokenKind
	name  string
	value JValue
}

type blockMode int

const (
	blockNone blockMode = iota
	blockArray
	blockObject
)

type parser struct {
	buf *buffer
	// blocks maintains our current nesting context; the last element is the innermost block.
	blocks        []blockMode
	fieldNameMode bool
}

func newParser(s string) *parser { return &parser{buf: newBuffer(s), fieldNameMode: true} }

// failure is the exception that Parser.fail throws.
func (p *parser) failure(msg string, cause error) *ParseException {
	return newParseException(msg+"\nNear: "+p.buf.near(), cause)
}

func (p *parser) block() blockMode {
	if len(p.blocks) == 0 {
		return blockNone
	}
	return p.blocks[len(p.blocks)-1]
}

func (p *parser) closeBlock() {
	if len(p.blocks) > 0 {
		p.blocks = p.blocks[:len(p.blocks)-1]
	}
}

func (p *parser) parseString() string {
	s, thrown := rt.Try(p.buf.unquote)
	if thrown == nil {
		return s
	}
	if _, ok := thrown.(*ParseException); ok {
		panic(thrown)
	}
	panic(p.failure("unexpected string end", thrown))
}

func (p *parser) parseNumber() JValue {
	b := p.buf
	wasInt, doubleVal := true, false

	// Back up and mark the buffer so that we can extract a substring after
	// that contains the whole value.
	b.cur--
	b.mark()
	for wasInt {
		switch c := b.next(); c {
		case '.', 'e', 'E':
			doubleVal = true
		case '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-', '+':
			// continue
		default:
			wasInt = false
			if c != eof {
				b.cur-- // don't include the last character
			}
		}
	}
	b.cur++ // substring is exclusive to the last index
	value := decodeUTF16(b.substring())
	b.cur-- // back up so our current pointer is in the right place

	if doubleVal {
		// Numbers that are out of range become infinite or zero, as in Java.
		num, err := strconv.ParseFloat(value, 64)
		if err != nil && !errors.Is(err, strconv.ErrRange) {
			panic(newNumberFormatException(value))
		}
		return NewJDouble(num)
	}
	num, ok := new(big.Int).SetString(value, 10)
	if !ok {
		panic(newNumberFormatException(value))
	}
	return NewJInt(num)
}

func newNumberFormatException(s string) *rt.Throwable {
	return rt.NewThrowableOf("java.lang.NumberFormatException", fmt.Sprintf("For input string: \"%s\"", s))
}

// follows tests whether the next characters are those of s, reading up to the first difference.
func (p *parser) follows(s string) bool {
	for i := 0; i < len(s); i++ {
		if p.buf.next() != uint16(s[i]) {
			return false
		}
	}
	return true
}

// nextToken parses the next token from the stream.
func (p *parser) nextToken() token {
	for {
		switch c := p.buf.next(); c {
		case '{':
			p.blocks = append(p.blocks, blockObject)
			p.fieldNameMode = true
			return token{kind: tokenOpenObj}
		case '}':
			p.closeBlock()
			return token{kind: tokenCloseObj}
		case '"':
			if p.fieldNameMode && p.block() == blockObject {
				return token{kind: tokenFieldStart, name: p.parseString()}
			}
			p.fieldNameMode = true
			return token{kind: tokenValue, value: NewJString(p.parseString())}
		case 't':
			p.fieldNameMode = true
			if p.follows("rue") {
				return token{kind: tokenValue, value: NewJBool(true)}
			}
			panic(p.failure("expected boolean", nil))
		case 'f':
			p.fieldNameMode = true
			if p.follows("alse") {
				return token{kind: tokenValue, value: NewJBool(false)}
			}
			panic(p.failure("expected boolean", nil))
		case 'n':
			p.fieldNameMode = true
			if p.follows("ull") {
				return token{kind: tokenValue, value: JNull}
			}
			panic(p.failure("expected null", nil))
		case ':':
			if p.block() == blockArray {
				panic(p.failure("Colon in an invalid position", nil))
			}
			p.fieldNameMode = false
		case '[':
			p.blocks = append(p.blocks, blockArray)
			return token{kind: tokenOpenArr}
		case ']':
			p.fieldNameMode = true
			p.closeBlock()
			return token{kind: tokenCloseArr}
		case '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '-':
			p.fieldNameMode = true
			return token{kind: tokenValue, value: p.parseNumber()}
		case ' ', '\n', ',', '\r', '\t':
			// ignore
		case eof:
			return token{kind: tokenEnd}
		default:
			panic(p.failure("unknown token "+decodeUTF16([]uint16{c}), nil))
		}
	}
}

// --- Buffer ---

// eof is (-1).asInstanceOf[Char].
const eof uint16 = 0xFFFF

// segmentSize is the segment size of the pool Segments.
const segmentSize = 1000

// buffer is Buffer, the input divided into one or more segments of UTF-16 units. The segments are visible in the
// "Near: .." part of the messages, which shows characters of the current segment only.
type buffer struct {
	in             []uint16 // what the reader has not delivered yet
	builder        []uint16
	offset         int // how far into the current segment we've read data
	curMark        int
	curMarkSegment int
	eofIsFailure   bool
	segments       [][]uint16
	segment        []uint16
	cur            int // Pointer which points current parsing location
	curSegmentIdx  int // Pointer which points current segment
}

func newBuffer(s string) *buffer {
	segment := make([]uint16, segmentSize)
	return &buffer{in: utf16.Encode([]rune(s)), curMark: -1, curMarkSegment: -1, segments: [][]uint16{segment}, segment: segment}
}

func decodeUTF16(units []uint16) string { return string(utf16.Decode(units)) }

// mark marks the current point so that future substring calls will extract the
// value from this point to whatever point the buffer has advanced to.
func (b *buffer) mark() {
	if b.curSegmentIdx > 0 {
		segment := b.segments[b.curSegmentIdx]
		b.segments = slices.Delete(b.segments, b.curSegmentIdx, b.curSegmentIdx+1)
		b.segments[0] = segment
		b.curSegmentIdx = 0
	}

	b.curMark = b.cur
	b.curMarkSegment = b.curSegmentIdx
}

// next reads the next character; reads new data from the reader if necessary.
func (b *buffer) next() uint16 {
	if b.cur >= b.offset && b.read() < 0 {
		if b.eofIsFailure {
			panic(newParseException("unexpected eof", nil))
		}
		return eof
	}
	c := b.segment[b.cur]
	b.cur++
	return c
}

// substring slices from the last marked point to the current index.
func (b *buffer) substring() []uint16 {
	if b.curSegmentIdx == b.curMarkSegment {
		return b.segment[b.curMark : b.cur-1]
	}
	// slower path for case when string is in two or more segments
	segmentCount := b.curSegmentIdx - b.curMarkSegment + 1
	chars := make([]uint16, 0, segmentCount*segmentSize-b.curMark-(segmentSize-b.cur)-1)
	for i := b.curMarkSegment; i <= b.curSegmentIdx; i++ {
		start, end := 0, segmentSize
		if i == b.curMarkSegment {
			start = b.curMark
		}
		if i == b.curSegmentIdx {
			end = b.cur - 1
		}
		chars = append(chars, b.segments[i][start:end]...)
	}

	b.curMarkSegment = -1
	b.curMark = -1

	return chars
}

// near is the text around the current location. As in lift-json, it includes the character after the last one read;
// at the end of the input this is U+0000.
func (b *buffer) near() string {
	start := max(b.cur-20, 0)
	return decodeUTF16(b.segment[start:min(b.cur+1, segmentSize)])
}

// read reads the next available block from the reader. Returns -1 if there's
// nothing more to read.
func (b *buffer) read() int {
	if b.offset >= len(b.segment) {
		b.offset = 0
		if b.curMarkSegment == -1 {
			b.curSegmentIdx = 0
		} else {
			b.curSegmentIdx++
			if b.curSegmentIdx >= len(b.segments) {
				b.segments = append(b.segments, make([]uint16, segmentSize))
			}
		}
		b.segment = b.segments[b.curSegmentIdx]
	}

	if len(b.in) == 0 {
		return -1
	}
	length := copy(b.segment[b.offset:], b.in)
	b.in = b.in[length:]
	b.cur = b.offset
	b.offset += length
	return length
}

// hexChars translates JSON hex unicode strings (\u12AF) into characters. Each number in the array corresponds to
// the 4-bit value that one number in the hex string will represent. As in lift-json, other ASCII characters are
// accepted, too; characters outside of ASCII are out of bounds.
var hexChars = func() (chars [128]int) {
	for i := 0; i < 10; i++ {
		chars[i+'0'] = i
	}
	for i := 0; i < 16; i++ {
		chars[i+'a'] = 10 + i
		chars[i+'A'] = 10 + i
	}
	return chars
}()

// unquote reads the rest of a string literal, up to and including the closing quote.
func (b *buffer) unquote() string {
	b.eofIsFailure = true
	b.mark()
	for c := b.next(); c != '"'; c = b.next() {
		if c == '\\' {
			s := b.unquoteEscaped()
			b.eofIsFailure = false
			return s
		}
	}
	b.eofIsFailure = false
	return decodeUTF16(b.substring())
}

// unquoteEscaped is unquote0: it continues after the first backslash of a string literal.
func (b *buffer) unquoteEscaped() string {
	b.builder = b.builder[:0]
	for c := uint16('\\'); c != '"'; c = b.next() {
		if c != '\\' {
			continue
		}
		b.builder = append(b.builder, b.substring()...)
		switch b.next() {
		case '"':
			b.builder = append(b.builder, '"')
		case '\\':
			b.builder = append(b.builder, '\\')
		case '/':
			b.builder = append(b.builder, '/')
		case 'b':
			b.builder = append(b.builder, '\b')
		case 'f':
			b.builder = append(b.builder, '\f')
		case 'n':
			b.builder = append(b.builder, '\n')
		case 'r':
			b.builder = append(b.builder, '\r')
		case 't':
			b.builder = append(b.builder, '\t')
		case 'u':
			chars := [4]uint16{b.next(), b.next(), b.next(), b.next()}
			finalChar := 0
			for _, char := range chars {
				finalChar = finalChar<<4 | hexChars[char]
			}
			b.builder = append(b.builder, uint16(finalChar))
		default:
			// the unknown escape character itself is dropped
			b.builder = append(b.builder, '\\')
		}
		b.mark()
	}
	b.builder = append(b.builder, b.substring()...)
	return decodeUTF16(b.builder)
}
