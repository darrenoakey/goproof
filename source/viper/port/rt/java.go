package rt

import (
	"math"
	"math/big"
	"reflect"
	"strconv"
	"strings"
	"unicode/utf8"
)

// NewMalformedInputException is java.nio.charset.MalformedInputException, an
// IOException subclass.
func NewMalformedInputException(length int) *IOException {
	return &IOException{NewThrowable("java.nio.charset.MalformedInputException", "Input length = " + strconv.Itoa(length))}
}

// malformedLen is the length the JDK's UTF-8 decoder reports for the malformed
// sequence at the start of b, whose first rune is known to be invalid.
func malformedLen(b []byte) int {
	lo, hi, n := byte(0x80), byte(0xBF), 0
	switch c := b[0]; {
	case c >= 0xC2 && c <= 0xDF:
		n = 2
	case c >= 0xE0 && c <= 0xEF:
		n = 3
		if c == 0xE0 {
			lo = 0xA0
		} else if c == 0xED {
			// A surrogate: the JDK consumes all three well-formed bytes at once.
			if len(b) > 2 && b[1]&0xC0 == 0x80 && b[2]&0xC0 == 0x80 {
				return 3
			}
		}
	case c >= 0xF0 && c <= 0xF4:
		n = 4
		if c == 0xF0 {
			lo = 0x90
		} else if c == 0xF4 {
			hi = 0x8F
		}
	default:
		return 1
	}
	k := 1
	for k < n && k < len(b) && b[k] >= lo && b[k] <= hi {
		lo, hi = 0x80, 0xBF
		k++
	}
	return k
}

// malformedUTF8 returns the length of the first malformed sequence, or 0.
func malformedUTF8(b []byte) int {
	for i := 0; i < len(b); {
		r, n := utf8.DecodeRune(b[i:])
		if r == utf8.RuneError && n == 1 {
			return malformedLen(b[i:])
		}
		i += n
	}
	return 0
}

// DecodeUTF8 is new String(bytes): every malformed sequence becomes U+FFFD.
func DecodeUTF8(b []byte) string {
	var out strings.Builder
	for i := 0; i < len(b); {
		r, n := utf8.DecodeRune(b[i:])
		if r == utf8.RuneError && n == 1 {
			n = malformedLen(b[i:])
		}
		out.WriteRune(r)
		i += n
	}
	return out.String()
}

// FormatF is java.util.Formatter's %.<prec>f: the shortest decimal form of v
// rounded half up (Go rounds the exact binary value half to even).
func FormatF(v float64, prec int) string {
	if math.IsNaN(v) {
		return "NaN"
	}
	if math.IsInf(v, 0) {
		if v < 0 {
			return "-Infinity"
		}
		return "Infinity"
	}
	neg := math.Signbit(v)
	s := strconv.FormatFloat(math.Abs(v), 'f', -1, 64)
	ip, fp, _ := strings.Cut(s, ".")
	up := false
	if len(fp) > prec {
		up = fp[prec] >= '5'
		fp = fp[:prec]
	} else {
		fp += strings.Repeat("0", prec-len(fp))
	}
	digits := ip + fp
	if up {
		n, _ := new(big.Int).SetString(digits, 10)
		w := len(digits)
		digits = n.Add(n, big.NewInt(1)).String()
		if len(digits) < w {
			digits = strings.Repeat("0", w-len(digits)) + digits
		}
	}
	out := digits[:len(digits)-prec]
	if prec > 0 {
		out += "." + digits[len(digits)-prec:]
	}
	if neg {
		out = "-" + out
	}
	return out
}

// JavaSplit is String.split for a literal, non-empty separator: trailing empty
// strings are removed, and a string without the separator is returned whole.
func JavaSplit(s, sep string) []string {
	if !strings.Contains(s, sep) {
		return []string{s}
	}
	out := strings.Split(s, sep)
	for len(out) > 0 && out[len(out)-1] == "" {
		out = out[:len(out)-1]
	}
	return out
}

// NewBigIntString is BigInt(s): the decimal integer denoted by s.
func NewBigIntString(s string) *big.Int {
	n, _ := new(big.Int).SetString(s, 10)
	return n
}

// LinesWithSeparators is StringOps.linesWithSeparators: each line keeps its
// terminator (\n, \r or \r\n); a final unterminated line has none.
func LinesWithSeparators(s string) []string {
	var out []string
	for len(s) > 0 {
		i := strings.IndexAny(s, "\r\n")
		if i < 0 {
			return append(out, s)
		}
		end := i + 1
		if s[i] == '\r' && end < len(s) && s[end] == '\n' {
			end++
		}
		out = append(out, s[:end])
		s = s[end:]
	}
	return out
}

// LinesIterator is StringOps.linesIterator: lines end at \n, \r or \r\n, and no
// empty line follows a final terminator.
func LinesIterator(s string) []string {
	var out []string
	for len(s) > 0 {
		i := strings.IndexAny(s, "\r\n")
		if i < 0 {
			return append(out, s)
		}
		out = append(out, s[:i])
		if s[i] == '\r' && i+1 < len(s) && s[i+1] == '\n' {
			i++
		}
		s = s[i+1:]
	}
	return out
}

// JavaClassName is getClass.getName for a translated class or object declared
// in the Scala package pkg.
func JavaClassName(pkg string, x any) string {
	t := reflect.TypeOf(x)
	for t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	n := t.Name()
	if p, ok := x.(Product); ok && (n == p.ProductPrefix()+"T" || n == p.ProductPrefix()+"ObjT") {
		n = p.ProductPrefix() + "$"
	}
	return pkg + "." + n
}

// JavaTrim is String.trim: strips every leading and trailing char <= ' '.
func JavaTrim(s string) string {
	return strings.TrimFunc(s, func(r rune) bool { return r <= ' ' })
}

// ScalaClassName is getClass.getName for a class of an unknown subpackage of a
// translated repository; it only has to be a stable logger name.
func ScalaClassName(x any) string {
	t := reflect.TypeOf(x)
	for t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	return JavaClassName("viper."+t.PkgPath()[strings.LastIndexByte(t.PkgPath(), '/')+1:], x)
}

// DoubleToString is Double.toString: plain notation for 1e-3 <= |f| < 1e7 and for zero, otherwise computerised
// scientific notation such as 1.0E-4.
func DoubleToString(f float64) string {
	abs := math.Abs(f)
	switch {
	case math.IsNaN(f):
		return "NaN"
	case math.IsInf(f, 1):
		return "Infinity"
	case math.IsInf(f, -1):
		return "-Infinity"
	case abs == 0 || (abs >= 1e-3 && abs < 1e7):
		s := strconv.FormatFloat(f, 'f', -1, 64)
		if !strings.Contains(s, ".") {
			s += ".0"
		}
		return s
	}
	mantissa, exponent, _ := strings.Cut(strconv.FormatFloat(f, 'E', -1, 64), "E")
	if !strings.Contains(mantissa, ".") {
		mantissa += ".0"
	}
	e, _ := strconv.Atoi(exponent)
	return mantissa + "E" + strconv.Itoa(e)
}
