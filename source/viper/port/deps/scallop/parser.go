// Stand-in for org.rogach.scallop 4.0.4: argument parsing (Scallop.parse, ScallopArgListLoader, ArgumentTokenizer).
//
// Source: deps scallop (library stand-in, not a Viper source file)

package scallop

import (
	"fmt"
	"io"
	"os"
	"strings"
	"unicode"

	"gobra-direct/viper/rt"
)

// parsedOption is an option invocation found on the command line.
type parsedOption struct {
	option     *cliOption
	invocation string
	args       []string
}

// callsOf returns the invocations of an option.
func (c *ScallopConf) callsOf(o *cliOption) []call {
	var calls []call
	for _, x := range c.parsed {
		if x.option == o {
			calls = append(calls, call{F1: x.invocation, F2: x.args})
		}
	}
	return calls
}

// joinArgs is args.map(_._2.mkString(" ")).mkString(" ").
func joinArgs(calls []call) string {
	var args []string
	for _, x := range calls {
		args = append(args, strings.Join(x.F2, " "))
	}
	return strings.Join(args, " ")
}

// getHelpOption returns the user-defined help option, or else the built-in one, which has the short name 'h'
// unless another option uses it.
func (c *ScallopConf) getHelpOption() *cliOption {
	return c.helpOpt.Get(func() *cliOption {
		short := 'h'
		for _, o := range c.opts {
			if o.name == "help" {
				return o
			}
			for _, sh := range o.shortNames() {
				if sh == 'h' {
					short = 0
				}
			}
		}
		return &cliOption{name: "help", short: short, descr: "Show help message", argType: argFlag, noshort: short == 0}
	})
}

// getOptionWithShortName finds an option, that responds to this short name, or returns nil.
func (c *ScallopConf) getOptionWithShortName(short rune) *cliOption {
	for _, o := range c.opts {
		if o.hasRequiredShortName(short) {
			return o
		}
	}
	for _, o := range c.opts {
		for _, sh := range o.shortNames() {
			if sh == short {
				return o
			}
		}
	}
	if o := c.getHelpOption(); o.hasRequiredShortName(short) {
		return o
	}
	return nil
}

// getOptionWithLongName finds an option, that responds to this long name, or returns nil.
func (c *ScallopConf) getOptionWithLongName(name string) *cliOption {
	for _, o := range c.opts {
		if o.name == name {
			return o
		}
	}
	if name == "help" {
		return c.getHelpOption()
	}
	return nil
}

// isOptionName tests whether this string contains option name, not some number.
func isOptionName(s string) bool {
	r := []rune(s)
	// Char.isDigit sees one UTF-16 unit, so digits outside of the BMP do not count.
	return len(r) > 1 && r[0] == '-' && !(r[1] <= 0xFFFF && unicode.IsDigit(r[1]))
}

// parse is Scallop.parse: it parses the argument into list of options and their arguments. There are no
// number-only options, so arguments like -5 are trailing ones.
func (c *ScallopConf) parse(args []string) []parsedOption {
	var acc []parsedOption
	var leadingArgs []string

next:
	for len(args) > 0 {
		head, tail := args[0], args[1:]
		if head == "--" {
			// separator overrides any options that may follow, all remaining arguments go into trailing arguments
			return append(acc, parseRest(leadingArgs, nil, tail)...)
		}
		if !isOptionName(head) {
			// head is not an option, so it is a "leading trailing argument":
			// trailing argument that may be followed by some options
			leadingArgs = append(leadingArgs, head)
			args = tail
			continue
		}

		var option *cliOption
		var invocation string
		if strings.HasPrefix(head, "--") {
			// parse --arg=value option style
			for _, o := range c.opts {
				if arg, ok := strings.CutPrefix(head, "--"+o.name+"="); ok {
					// Scala splits at the first '=', which may be part of the option name.
					if i := strings.Index(o.name, "="); i >= 0 {
						arg = o.name[i+1:] + "=" + arg
					}
					invocation, _, _ = strings.Cut(o.name, "=")
					acc = append(acc, parsedOption{option: o, invocation: invocation, args: []string{arg}})
					args = tail
					continue next
				}
			}
			// parse --arg value... option style
			invocation = head[2:]
			option = c.getOptionWithLongName(invocation)
			if option == nil {
				panic(newUnknownOption(invocation))
			}
		} else {
			chars := []rune(head)
			option = c.getOptionWithShortName(chars[1])
			if option == nil {
				panic(newUnknownOption(string(chars[1])))
			}
			if len(chars) > 2 {
				rest := string(chars[2:])
				if option.argType == argFlag {
					rest = "-" + rest
				}
				args = rt.Concat([]string{string(chars[:2]), rest}, tail)
				continue
			}
			invocation = head[1:]
		}

		matched := 0
		if option.argType == argSingle {
			matched = min(1, len(tail))
		}
		if matched == len(tail) {
			// proceed to trailing args parsing
			return append(acc, parseRest(leadingArgs, &parsedOption{option: option, invocation: invocation}, tail)...)
		}
		acc = append(acc, parsedOption{option: option, invocation: invocation, args: tail[:matched:matched]})
		args = tail[matched:]
	}

	if len(leadingArgs) == 0 {
		return acc
	}
	// only trailing args left - proceed to trailing args parsing
	return append(acc, parseRest(nil, nil, leadingArgs)...)
}

// parseRest is goParseRest of Scallop.parse: it parses the last option together with the trailing arguments.
//
// This package defines neither trailing-argument options nor options of type LIST. TrailingArgumentsParser
// then has nothing to match arguments with, so that all of them are excess arguments.
func parseRest(leadingArgs []string, last *parsedOption, trailingArgs []string) []parsedOption {
	var out []parsedOption
	if last != nil {
		matched := 0
		if last.option.argType == argSingle {
			if len(trailingArgs) == 0 {
				panic(newWrongOptionFormat(last.option.name, "", "you should provide exactly one argument"))
			}
			matched = 1
		}
		out = append(out, parsedOption{option: last.option, invocation: last.invocation, args: trailingArgs[:matched:matched]})
		trailingArgs = trailingArgs[matched:]
	}

	excess := leadingArgs
	if len(excess) == 0 {
		excess = trailingArgs
	}
	if len(excess) > 0 {
		panic(newScallopException("ExcessArguments", fmt.Sprintf("Excess arguments provided: '%s'", strings.Join(excess, " "))))
	}
	return out
}

// loadArgList is ScallopArgListLoader.loadArgList: if the first argument is "@file" or "@--", all
// arguments are read from that file or from stdin instead.
func loadArgList(args []string) []string {
	if len(args) == 0 || !strings.HasPrefix(args[0], "@") {
		return args
	}
	filename := "<stdin>"
	inputStream := os.Stdin
	if args[0] != "@--" {
		// read options from a file (canned config)
		filename = args[0][1:]
		f, err := os.Open(filename)
		if err != nil {
			panic(rt.NewFileNotFoundException(filename, err))
		}
		inputStream = f
	}
	defer inputStream.Close()
	content, err := io.ReadAll(inputStream)
	if err != nil {
		// Java already fails to open a directory
		panic(rt.NewFileNotFoundException(filename, err))
	}
	tokens, expected := tokenize([]rune(string(content)))
	if expected != "" {
		panic(newScallopException("OptionReaderFailure",
			fmt.Sprintf("Unexpected end of file when reading options from %s, expected %s", filename, expected)))
	}
	return tokens
}

// tokenize is ArgumentTokenizer.tokenize. It splits the input into individual arg tokens, accounting for
// quotes and whitespace escaping. If the input ends too early, expected tells what is missing. The results
// Failed and "remaining input" of the Scala parser cannot occur: every non-empty rest starts a token.
//
// Tokenisation mechanism should be as similar to shell as possible - content in single quotes
// is passed through as-is, content in double quotes allows escaping of `"` and `\` characters
// via `\` character, and `\` outside quotes can be used to escape any character whatsoever.
func tokenize(input []rune) (tokens []string, expected string) {
	i, l := 0, len(input)
	for {
		for i < l && isWhitespace(input[i]) {
			i++
		}
		if i == l {
			return tokens, ""
		}
		var b strings.Builder
		for i < l && !isWhitespace(input[i]) {
			switch input[i] {
			case '\'':
				i++
				for i < l && input[i] != '\'' {
					b.WriteRune(input[i])
					i++
				}
				if i == l {
					return nil, "'"
				}
				i++
			case '"':
				i++
				for i < l && input[i] != '"' {
					if input[i] == '\\' {
						if i+1 == l {
							return nil, "escaped char"
						}
						if input[i+1] != '\\' && input[i+1] != '"' {
							b.WriteRune('\\')
						}
						i++
					}
					b.WriteRune(input[i])
					i++
				}
				if i == l {
					return nil, "\""
				}
				i++
			case '\\':
				if i+1 == l {
					return nil, "escaped char"
				}
				b.WriteRune(input[i+1])
				i += 2
			default:
				b.WriteRune(input[i])
				i++
			}
		}
		tokens = append(tokens, b.String())
	}
}

// isWhitespace is java.lang.Character.isWhitespace.
func isWhitespace(r rune) bool {
	switch {
	case r >= '\t' && r <= '\r', r >= 0x1C && r <= 0x1F:
		return true
	case r == 0x00A0, r == 0x2007, r == 0x202F:
		return false
	}
	return unicode.In(r, unicode.Z)
}
