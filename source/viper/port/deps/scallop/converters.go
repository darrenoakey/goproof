// Stand-in for org.rogach.scallop 4.0.4: ValueConverter, ArgType and DefaultConverters.
//
// Source: deps scallop (library stand-in, not a Viper source file)

package scallop

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"

	"gobra-direct/viper/rt"
)

// argType is ArgType: the possible arg types by number of arguments they can take. ArgType.LIST is left
// out, since no converter of this package has it.
type argType int

const (
	// argFlag: Option takes no argument. At all. It is either there or it isn't.
	argFlag argType = iota
	// argSingle: Option takes only one argument. (for example, .opt[Int])
	argSingle
)

// call is one invocation of an option: the name it was invoked by and its arguments.
type call = rt.Tuple2[string, []string]

// ValueConverter is a converter from list of plain strings to something meaningful.
type ValueConverter[A any] struct {
	// parse takes a list of arguments to all option invocations.
	// It returns Left, if there was an error while parsing; Right(None), if no option was found;
	// and Right(Some(..)), if option was found.
	parse   func(s []call) rt.Either[string, rt.Option[A]]
	argType argType
}

// FlagConverter is flagConverter.
var FlagConverter = ValueConverter[bool]{
	argType: argFlag,
	parse: func(s []call) rt.Either[string, rt.Option[bool]] {
		switch {
		case len(s) == 1 && len(s[0].F2) == 0:
			return rt.Right[string](rt.Some(true))
		case len(s) == 0:
			return rt.Right[string](rt.None[bool]())
		default:
			return rt.Left[string, rt.Option[bool]]("too many arguments for flag option")
		}
	},
}

// StringConverter is stringConverter.
var StringConverter = SingleArgConverter(func(s string) string { return s }, nil)

// IntConverter is intConverter.
var IntConverter = SingleArgConverter(toInt, NumberHandler[int]("Int"))

// SingleArgConverter creates a converter for an option with a single argument.
// conv is the conversion function to use; it may panic with an exception on error.
// handler is an error handler function for writing custom error messages; nil is PartialFunction.empty.
func SingleArgConverter[A any](conv func(string) A, handler rt.PF[error, rt.Either[string, rt.Option[A]]]) ValueConverter[A] {
	return ValueConverter[A]{
		argType: argSingle,
		parse: func(s []call) rt.Either[string, rt.Option[A]] {
			switch {
			case len(s) == 1 && len(s[0].F2) == 1:
				return rt.TryCatch(func() rt.Either[string, rt.Option[A]] {
					return rt.Right[string](rt.Some(conv(s[0].F2[0])))
				}, func(e error) (rt.Either[string, rt.Option[A]], bool) {
					if handler != nil {
						if r, ok := handler(e); ok {
							return r, true
						}
					}
					switch e.(type) {
					case *rt.AssertionError, *rt.NotImplementedError:
						// a java.lang.Error is not an Exception
						return rt.Either[string, rt.Option[A]]{}, false
					}
					return rt.Left[string, rt.Option[A]](rt.Str(e)), true
				}, nil)
			case len(s) == 0:
				return rt.Right[string](rt.None[A]())
			default:
				return rt.Left[string, rt.Option[A]]("you should provide exactly one argument for this option")
			}
		},
	}
}

const numberFormatException = "java.lang.NumberFormatException"

// NumberHandler is a handler function for numeric types which expects a NumberFormatException and prints a more
// helpful error message. name is the type name to display.
//
// The exception is recognised by the name of its *rt.Throwable, since rt has no type for it.
func NumberHandler[A any](name string) rt.PF[error, rt.Either[string, rt.Option[A]]] {
	return func(e error) (rt.Either[string, rt.Option[A]], bool) {
		if t, ok := e.(*rt.Throwable); ok && t.Name == numberFormatException {
			return rt.Left[string, rt.Option[A]](fmt.Sprintf("bad %s value", name)), true
		}
		return rt.Either[string, rt.Option[A]]{}, false
	}
}

// toInt is String.toInt. Like Integer.parseInt, it accepts every decimal digit of the Basic Multilingual Plane.
func toInt(s string) int {
	ascii := strings.Map(func(r rune) rune {
		for _, digits := range unicode.Nd.R16 {
			if rune(digits.Lo) <= r && r <= rune(digits.Hi) {
				return '0' + (r-rune(digits.Lo))%10
			}
		}
		return r
	}, s)
	n, err := strconv.ParseInt(ascii, 10, 32)
	if err != nil {
		t := rt.NewThrowable(numberFormatException, "For input string: \""+s+"\"")
		panic(&t)
	}
	return int(n)
}
