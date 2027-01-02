// Stand-in for org.rogach.scallop 4.0.4 as used by ViperServer. The API is documented in API.md.
//
// Source: deps scallop (library stand-in, not a Viper source file)

package scallop

import (
	"fmt"
	"os"
	"unicode"

	"gobra-direct/viper/rt"
)

// ScallopConf is the base class for CLI parsers (ScallopConf, ScallopConfBase and the builder Scallop).
type ScallopConf struct {
	args     []string
	opts     []*cliOption
	helpOpt  rt.Lazy[*cliOption]
	parsed   []parsedOption
	verified bool
}

// NewScallopConf is the constructor ScallopConf(args).
func NewScallopConf(args []string) *ScallopConf {
	return &ScallopConf{args: args}
}

// printedName would be included in output when reporting errors.
const printedName = "scallop"

// cliOption is SimpleOption, the descriptor for a simple option, with the value type hidden in the functions.
type cliOption struct {
	name string
	// short is the explicitly set short name, 0 if there is none.
	short    rune
	descr    string
	required bool
	argType  argType
	argName  string
	hidden   bool
	noshort  bool

	// parse runs the converter: Left(message), or Right(whether a value was found).
	parse func(s []call) rt.Either[string, bool]
	// hasDefault is default().isDefined.
	hasDefault func() bool
	// valid is get(name).map(validator).getOrElse(true).
	valid func(s []call) bool
}

// shortNames are the short names that are suggested by the option implementation.
func (o *cliOption) shortNames() []rune {
	if o.noshort {
		return nil
	}
	if o.short != 0 {
		return []rune{o.short}
	}
	return []rune(o.name)[:1]
}

// hasRequiredShortName tests whether short was explicitly set as short name of this option.
func (o *cliOption) hasRequiredShortName(short rune) bool {
	return !o.noshort && o.short != 0 && o.short == short
}

// ScallopOption is a class to hold a reference to not-yet-computed option values.
type ScallopOption[A any] struct {
	name     string
	fn       func() rt.Option[A]
	supplied func() bool
	value    rt.Lazy[rt.Option[A]]
}

// Name is the name for the option.
func (o *ScallopOption[A]) Name() string { return o.name }

// ToOption retrieves the underlying value as an Option.
func (o *ScallopOption[A]) ToOption() rt.Option[A] { return o.value.Get(o.fn) }

// Apply retrieves the underlying value. Use only if you are completely sure that there is a value.
func (o *ScallopOption[A]) Apply() A { return o.ToOption().Get() }

// IsSupplied tests whether the underlying value was explicitly supplied by user.
func (o *ScallopOption[A]) IsSupplied() bool { return o.supplied() }

// Opt adds a new simple option definition to this config.
//
//   - name: name for new option, used as long option name in parsing, and for option identification.
//   - short: the short option name; 0 means the first character of the option name.
//   - descr: description for the option. Will be printed in help message, carefully formatted to 80 characters.
//   - default_: default value to use if option is not found in input arguments. It is a by-name parameter:
//     it is evaluated whenever the default is needed.
//   - validate: the function that validates the value (also a default one).
//   - required: is this option required?
//   - argName: the name for this option argument, as it will appear in help.
//   - hidden: hides description of this option from help.
//   - noshort: if set to true, then this option does not have any short name.
//   - group: option group to add this option to. Only nil (no group) is supported.
//   - conv: the converter for this option.
func (c *ScallopConf) Opt[A any](name string, short rune, descr string, default_ func() rt.Option[A], validate func(A) bool,
	required bool, argName string, hidden bool, noshort bool, group any, conv ValueConverter[A]) *ScallopOption[A] {
	if group != nil {
		panic(rt.NewIllegalArgumentException("option groups are not supported"))
	}
	if unicode.IsDigit([]rune(name)[0]) {
		panic(newScallopException("IllegalOptionParameters", fmt.Sprintf("First character of the option name must not be a digit: %s", name)))
	}

	defaultA := default_
	if conv.argType == argFlag {
		// The only converter of this type is FlagConverter, so A is bool.
		defaultA = func() rt.Option[A] {
			isTrue := default_().Contains(any(true).(A))
			return rt.Some(any(isTrue).(A))
		}
	}

	get := func(s []call) rt.Option[A] {
		r := conv.parse(s)
		if r.IsLeft() {
			if required {
				panic(newScallopException("MajorInternalException", "Oi, something went awfully wrong. Please report a bug to the developer of the library!"))
			}
			return rt.None[A]()
		}
		return r.RightGet().OrElse(defaultA)
	}

	o := &cliOption{
		name:     name,
		short:    short,
		descr:    descr,
		required: required,
		argType:  conv.argType,
		argName:  argName,
		hidden:   hidden,
		noshort:  noshort,
		parse: func(s []call) rt.Either[string, bool] {
			r := conv.parse(s)
			if r.IsLeft() {
				return rt.Left[string, bool](r.LeftGet())
			}
			return rt.Right[string, bool](r.RightGet().IsDefined())
		},
		hasDefault: func() bool { return defaultA().IsDefined() },
		valid:      func(s []call) bool { return get(s).Forall(validate) },
	}
	c.opts = append(c.opts, o)

	return &ScallopOption[A]{
		name: name,
		fn: func() rt.Option[A] {
			c.assertVerified()
			return get(c.callsOf(o))
		},
		supplied: func() bool {
			c.assertVerified()
			r := o.parse(c.callsOf(o))
			return r.IsRight() && r.RightGet()
		},
	}
}

// Verify verifies this configuration - parses the arguments, converts option values, runs validations.
// This method MUST be called at the end of all options definitions, attempts to access
// option values before it is called will result in runtime exception.
//
// Help output ends the process with exit code 0, and any error in the arguments with exit code 1.
func (c *ScallopConf) Verify() {
	rt.TryCatch(func() struct{} {
		c.verified = true
		c.verifyBuilder()
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		return struct{}{}, c.onError(e)
	}, nil)
}

// onError is called in event of any exception in arguments parsing. It handles only
// standard Scallop errors, letting all other pass through.
func (c *ScallopConf) onError(e error) bool {
	switch x := e.(type) {
	case *help:
		fmt.Println(c.formatHelp())
		rt.Exit(0)
	case *scallopException:
		if hasConsole() {
			fmt.Fprintf(os.Stderr, "[\u001b[31m%s\u001b[0m] Error: %s\n", printedName, x.GetMessage())
		} else {
			// no colors on output
			fmt.Fprintf(os.Stderr, "[%s] Error: %s\n", printedName, x.GetMessage())
		}
		rt.Exit(1)
	}
	return false
}

// hasConsole is System.console() != null: both standard input and standard output are terminals.
func hasConsole() bool {
	null, nullErr := os.Stat(os.DevNull)
	for _, f := range []*os.File{os.Stdin, os.Stdout} {
		info, err := f.Stat()
		if err != nil || info.Mode()&os.ModeCharDevice == 0 {
			return false
		}
		// The null device is a character device, but not a terminal.
		if nullErr == nil && os.SameFile(info, null) {
			return false
		}
	}
	return true
}

// assertVerified checks that this Conf object is verified. If it is not, throws an exception.
func (c *ScallopConf) assertVerified() {
	if !c.verified {
		panic(newScallopException("IncompleteBuildException", "It seems you tried to get option value before you constructed all options (maybe you forgot to call .verify method?). Please, move all extraction of values to after 'verify' method in ScallopConf."))
	}
}

// verifyBuilder is Scallop.verify. It parses arguments, makes sure no definitions clash, no garbage or unknown
// options are present, and all present arguments are in proper format.
func (c *ScallopConf) verifyBuilder() {
	// option identifiers must not clash (they are the long option names, too)
	names := map[string]bool{}
	for _, o := range c.opts {
		if names[o.name] {
			panic(newScallopException("IdenticalOptionNames", fmt.Sprintf("Option identifier '%s' is not unique", o.name)))
		}
		names[o.name] = true
	}
	// short options names must not clash
	shorts := map[rune]bool{}
	for _, o := range c.opts {
		if o.noshort || o.short == 0 {
			continue
		}
		if shorts[o.short] {
			panic(newScallopException("IdenticalOptionNames", fmt.Sprintf("Short option name '%c' is not unique", o.short)))
		}
		shorts[o.short] = true
	}

	// help is only shown if it is requested by the very first argument
	helpOpt := c.getHelpOption()
	if len(c.args) > 0 {
		first := c.args[0]
		if first == "--"+helpOpt.name || helpOpt.short != 0 && !helpOpt.noshort && first == "-"+string(helpOpt.short) {
			panic(newHelp())
		}
	}

	c.parsed = c.parse(loadArgList(c.args))

	for _, o := range c.opts {
		calls := c.callsOf(o)
		res := o.parse(calls)
		if res.IsLeft() {
			panic(newWrongOptionFormat(o.name, joinArgs(calls), res.LeftGet()))
		}
		if o.required && !res.RightGet() && !o.hasDefault() {
			panic(newScallopException("RequiredOptionNotFound", fmt.Sprintf("Required option '%s' not found", o.name)))
		}
		// validation
		if !o.valid(calls) {
			panic(newScallopException("ValidationFailure", fmt.Sprintf("Validation failure for '%s' option parameters: %s", o.name, joinArgs(calls))))
		}
	}
}

/* Exceptions */

// help is org.rogach.scallop.exceptions.Help: thrown when user requested help output (via "--help").
type help struct{ rt.Throwable }

func newHelp() *help {
	return &help{rt.NewThrowable("org.rogach.scallop.exceptions.Help", "")}
}

// scallopException is org.rogach.scallop.exceptions.ScallopException: the parent class for all
// exceptions thrown from this library. The subclasses differ in their name only.
type scallopException struct{ rt.Throwable }

func newScallopException(name string, message string) *scallopException {
	return &scallopException{rt.NewThrowable("org.rogach.scallop.exceptions."+name, message)}
}

func newUnknownOption(optionName string) *scallopException {
	return newScallopException("UnknownOption", fmt.Sprintf("Unknown option '%s'", optionName))
}

func newWrongOptionFormat(optionName string, args string, msg string) *scallopException {
	return newScallopException("WrongOptionFormat", fmt.Sprintf("Bad arguments for option '%s': '%s' - %s", optionName, args, msg))
}
