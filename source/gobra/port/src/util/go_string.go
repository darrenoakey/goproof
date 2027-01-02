// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/GoString.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import (
	"errors"
	"fmt"
	"math/big"
	"math/bits"
	"strings"
	"unicode"
	"unicode/utf16"
	"unicode/utf8"
)

// GoString retains the actual ordinary source object occurrence. Its
// sole immutable cell holds the existing byte-sequence value projection;
// this is not a separate occurrence ID or a Vector reference claim.
type goStringCell struct{ bytes string }
type GoString struct{ cell *goStringCell }

func newGoStringBytes(bytes string)GoString{return GoString{cell:&goStringCell{bytes:bytes}}}
func NewGoString(bytes []byte) GoString {return newGoStringBytes(string(bytes))}

// The zero native value is used by failed-result projections, not a
// constructor-produced source object. Preserve its old empty projection
// for ordinary callers; source reference admission rejects it.
func(s GoString) rawBytes()string{
    if s.cell==nil{return ""}
    return s.cell.bytes
}

func SourceGoStringSame(a,b GoString)(bool,bool){
    if a.cell==nil||b.cell==nil{return false,false}
    return a.cell==b.cell,true
}
func (s GoString) Bytes() []byte                  { return []byte(s.rawBytes()) }
func (s GoString) Length() *big.Int               { return big.NewInt(int64(len(s.rawBytes()))) }
func (s GoString) Concat(other GoString) GoString { return newGoStringBytes(s.rawBytes()+other.rawBytes()) }
func (s GoString) Equals(other any) bool {
	that, ok := other.(GoString)
	return ok && s.rawBytes() == that.rawBytes()
}

// GoStringUnapply mirrors GoString.unapply: Some(string.bytes). Bytes returns
// a fresh slice, preserving the immutable Scala Vector's value semantics.
func GoStringUnapply(s GoString) ([]byte, bool) { return s.Bytes(), true }

var sourceEmptyGoString=newGoStringBytes("")

func EmptyGoString() GoString { return sourceEmptyGoString }

func GoStringFromRawLiteral(content string) GoString {
	return newGoStringBytes(strings.ReplaceAll(content, "\r", ""))
}

func (s GoString) UTF8() string {
	var out strings.Builder
	for input := s.rawBytes(); len(input) > 0; {
		r, width := utf8.DecodeRuneInString(input)
		if r == utf8.RuneError && width == 1 {
			width = malformedUTF8Width(input)
		}
		out.WriteRune(r)
		input = input[width:]
	}
	return out.String()
}

// Java's UTF-8 decoder emits one replacement for an incomplete, otherwise
// valid prefix, and consumes the whole three-byte encoding of a surrogate.
func malformedUTF8Width(s string) int {
	b := s[0]
	width := 1
	switch {
	case b >= 0xc2 && b <= 0xdf:
		width = 2
	case b >= 0xe0 && b <= 0xef:
		width = 3
	case b >= 0xf0 && b <= 0xf4:
		width = 4
	}
	for i := 1; i < width && i < len(s); i++ {
		c := s[i]
		if c < 0x80 || c > 0xbf ||
			(i == 1 && ((b == 0xe0 && c < 0xa0) || (b == 0xf0 && c < 0x90) || (b == 0xf4 && c > 0x8f))) {
			return i
		}
	}
	return min(width, len(s))
}

func (s GoString) Quoted() string {
	var b strings.Builder
	b.WriteByte('"')
    raw:=s.rawBytes()
	for i := 0; i < len(raw); i++ {
		writeQuotedGoByte(&b, raw[i])
	}
	b.WriteByte('"')
	return b.String()
}

func writeQuotedGoByte(b *strings.Builder, v byte) {
	switch v {
	case 0x07:
		b.WriteString(`\a`)
	case 0x08:
		b.WriteString(`\b`)
	case 0x09:
		b.WriteString(`\t`)
	case 0x0a:
		b.WriteString(`\n`)
	case 0x0b:
		b.WriteString(`\v`)
	case 0x0c:
		b.WriteString(`\f`)
	case 0x0d:
		b.WriteString(`\r`)
	case 0x22:
		b.WriteString(`\"`)
	case 0x5c:
		b.WriteString(`\\`)
	default:
		if 0x20 <= v && v <= 0x7e {
			b.WriteByte(v)
		} else {
			fmt.Fprintf(b, `\x%02x`, v)
		}
	}
}

func GoStringFromInterpretedLiteral(content string) (GoString, error) {
	// Scala String indexing and Integer.parseInt operate on UTF-16 chars.
	chars := utf16.Encode([]rune(content))
	var bytes []byte
	for index := 0; index < len(chars); {
		if chars[index] != '\\' {
			r := rune(chars[index])
			if index+1 < len(chars) && chars[index] >= 0xd800 && chars[index] <= 0xdbff && chars[index+1] >= 0xdc00 && chars[index+1] <= 0xdfff {
				r = utf16.DecodeRune(r, rune(chars[index+1]))
				index++
			}
			bytes = utf8.AppendRune(bytes, r)
			index++
			continue
		}
		if index+1 >= len(chars) {
			return GoString{}, errors.New("incomplete string escape")
		}
		var err error
		bytes, index, err = appendGoEscape(bytes, chars, index)
		if err != nil {
			return GoString{}, err
		}
	}
	return NewGoString(bytes), nil
}

func appendGoEscape(bytes []byte, content []uint16, index int) ([]byte, int, error) {
	escape := content[index+1]
	switch escape {
	case 'a':
		return append(bytes, 0x07), index + 2, nil
	case 'b':
		return append(bytes, 0x08), index + 2, nil
	case 't':
		return append(bytes, 0x09), index + 2, nil
	case 'n':
		return append(bytes, 0x0a), index + 2, nil
	case 'v':
		return append(bytes, 0x0b), index + 2, nil
	case 'f':
		return append(bytes, 0x0c), index + 2, nil
	case 'r':
		return append(bytes, 0x0d), index + 2, nil
	case '"', '\'', '\\':
		return append(bytes, byte(escape)), index + 2, nil
	case 'x':
		return appendNumericGoEscape(bytes, content, index+2, 2, 16)
	case 'u':
		return appendUnicodeGoEscape(bytes, content, index+2, 4)
	case 'U':
		return appendUnicodeGoEscape(bytes, content, index+2, 8)
	default:
		if '0' <= escape && escape <= '7' {
			return appendNumericGoEscape(bytes, content, index+1, 3, 8)
		}
		return nil, 0, fmt.Errorf(`unknown string escape: \%s`, string(utf16.Decode([]uint16{escape})))
	}
}

func appendNumericGoEscape(bytes []byte, content []uint16, start, count, radix int) ([]byte, int, error) {
	value, err := parseGoEscapeDigits(content, start, count, radix)
	if err != nil {
		return nil, 0, err
	}
	if radix == 8 && value > 0xff {
		return nil, 0, fmt.Errorf("octal escape is larger than one byte: %o", value)
	}
	return append(bytes, byte(value)), start + count, nil
}

func appendUnicodeGoEscape(bytes []byte, content []uint16, start, count int) ([]byte, int, error) {
	value, err := parseGoEscapeDigits(content, start, count, 16)
	if err != nil {
		return nil, 0, err
	}
	if value < 0 || value > utf8.MaxRune || (0xd800 <= value && value <= 0xdfff) {
		// Java's %x formats a negative int in unsigned two's-complement form.
		return nil, 0, fmt.Errorf("invalid Unicode code point: %x", uint32(value))
	}
	return utf8.AppendRune(bytes, rune(value)), start + count, nil
}

func parseGoEscapeDigits(content []uint16, start, count, radix int) (int32, error) {
	if start+count > len(content) {
		return 0, errors.New("incomplete string escape")
	}
	chars := content[start : start+count]
	value, ok := parseJavaInt(chars, radix)
	if !ok {
		return 0, fmt.Errorf("invalid string escape: %s", string(utf16.Decode(chars)))
	}
	return value, nil
}

func parseJavaInt(chars []uint16, radix int) (int32, bool) {
	sign := int64(1)
	if len(chars) > 0 && (chars[0] == '-' || chars[0] == '+') {
		if chars[0] == '-' {
			sign = -1
		}
		chars = chars[1:]
	}
	if len(chars) == 0 {
		return 0, false
	}
	var value int64
	for _, c := range chars {
		digit := javaDigit(c)
		if digit < 0 || digit >= radix {
			return 0, false
		}
		value = value*int64(radix) + int64(digit)
		if sign*value < -(1<<31) || sign*value > (1<<31)-1 {
			return 0, false
		}
	}
	return int32(sign * value), true
}

func javaDigit(c uint16) int {
	switch {
	case 'A' <= c && c <= 'Z':
		return int(c-'A') + 10
	case 'a' <= c && c <= 'z':
		return int(c-'a') + 10
	case 0xff21 <= c && c <= 0xff3a:
		return int(c-0xff21) + 10
	case 0xff41 <= c && c <= 0xff5a:
		return int(c-0xff41) + 10
	}
	for _, r := range unicode.Nd.R16 {
		if r.Lo <= c && c <= r.Hi && (c-r.Lo)%r.Stride == 0 {
			return int((c-r.Lo)/r.Stride) % 10
		}
	}
	return -1
}

// HashCode follows Scala's signed Byte element hashing and indexed sequence
// hash, including its arithmetic progression branch.
// Indexed hashing algorithm: Scala 2.13.18 MurmurHash3.scala, copyright EPFL
// and Lightbend, Inc. dba Akka, licensed under Apache License 2.0
// (https://www.apache.org/licenses/LICENSE-2.0).
func (s GoString) HashCode() int32 {
	const seed uint32 = 'S'*31*31 + 'e'*31 + 'q'
	raw:=s.rawBytes()
	n := len(raw)
	if n == 0 {
		return int32(goSeqAvalanche(seed))
	}
	first := goByteHash(raw[0])
	h := goSeqMix(seed, first)
	if n == 1 {
		return int32(goSeqAvalanche(h ^ 1))
	}
	h0 := h
	prev := goByteHash(raw[1])
	diff := prev - first
	for i := 2; i < n; i++ {
		h = goSeqMix(h, prev)
		hash := goByteHash(raw[i])
		if diff != hash-prev || diff == 0 {
			h = goSeqMix(h, hash)
			for i++; i < n; i++ {
				h = goSeqMix(h, goByteHash(raw[i]))
			}
			return int32(goSeqAvalanche(h ^ uint32(n)))
		}
		prev = hash
	}
	return int32(goSeqAvalanche(goSeqMix(goSeqMix(h0, diff), prev)))
}

func goByteHash(v byte) uint32 { return uint32(int32(int8(v))) }
func goSeqMix(hash, data uint32) uint32 {
	data *= 0xcc9e2d51
	data = bits.RotateLeft32(data, 15)
	data *= 0x1b873593
	return bits.RotateLeft32(hash^data, 13)*5 + 0xe6546b64
}

func goSeqAvalanche(h uint32) uint32 {
	h ^= h >> 16
	h *= 0x85ebca6b
	h ^= h >> 13
	h *= 0xc2b2ae35
	h ^= h >> 16
	return h
}

// The actual GoString ordinary class overrides equals and hashCode with
// signed-byte Vector content semantics. The zero failed-result sentinel
// is not a source-produced object; it cannot enter this selected key law.
func SourceGoStringEqual(a,b GoString)(bool,bool){
    if a.cell==nil||b.cell==nil{return false,false}
    return a.rawBytes()==b.rawBytes(),true
}
func SourceGoStringHash(s GoString)(uint32,bool){
    if s.cell==nil{return 0,false}
    return uint32(s.HashCode()),true
}
