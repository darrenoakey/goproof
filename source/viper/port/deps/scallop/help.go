// Stand-in for org.rogach.scallop 4.0.4: help output (ScallopHelpFormatter, Formatter).
//
// Source: deps scallop (library stand-in, not a Viper source file)

package scallop

import (
	"sort"
	"strings"
	"unicode/utf16"
)

const (
	// columnPadding is the distance between option name and description column.
	columnPadding = 3
	defaultWidth  = 80
	indent        = 2
)

// formatHelp is ScallopHelpFormatter.formatHelp for a builder without version, option groups, trailing
// arguments and subcommands.
func (c *ScallopConf) formatHelp() string {
	var options []*cliOption
	for _, o := range c.opts {
		if !o.hidden && o.name != "help" && o.name != "version" {
			options = append(options, o)
		}
	}
	sort.SliceStable(options, func(i, j int) bool {
		return strings.ToLower(options[i].name) < strings.ToLower(options[j].name)
	})
	if o := c.getHelpOption(); !o.hidden {
		options = append(options, o)
	}
	for _, o := range c.opts {
		if o.name == "version" && !o.hidden {
			options = append(options, o)
		}
	}

	// remove trailing whitespace
	lines := javaSplit(c.format(options, defaultWidth), "\n")
	for i, l := range lines {
		lines[i] = strings.TrimRightFunc(l, isWhitespace)
	}
	return strings.Join(lines, "\n")
}

// argLine is the line that would be printed as definition of this option in help output.
func (c *ScallopConf) argLine(o *cliOption) string {
	var names []string
	for _, sh := range o.shortNames() {
		if c.getOptionWithShortName(sh) == o {
			names = append(names, "-"+string(sh))
		}
	}
	line := strings.Join(append(names, "--"+o.name), ", ")
	if o.argType == argSingle {
		line += "  <" + o.argName + ">"
	}
	return line
}

// format is Formatter.format.
func (c *ScallopConf) format(options []*cliOption, width int) string {
	argPadding := func(arg string) int {
		if strings.HasPrefix(arg, "--") {
			return 4
		}
		return 0
	}
	argWidth := 0
	for _, o := range options {
		arg := c.argLine(o)
		argWidth = max(argWidth, argPadding(arg)+size(arg))
	}
	totalIndent := argWidth + columnPadding + indent

	var lines []string
	for _, o := range options {
		var text []string
		if o.descr != "" {
			for _, l := range javaSplit(o.descr, "\n") {
				for _, wrapped := range wrap(javaSplit(l, " "), width-totalIndent) {
					text = append(text, strings.Repeat(" ", totalIndent)+wrapped)
				}
			}
		}
		arg := c.argLine(o)
		argStr := strings.Repeat(" ", indent+argPadding(arg)) + arg
		if len(text) == 0 {
			lines = append(lines, argStr)
			continue
		}
		// The first totalIndent characters of text are spaces.
		lines = append(lines, argStr+text[0][size(argStr):])
		lines = append(lines, text[1:]...)
	}
	return strings.Join(lines, "\n")
}

// wrap carefully wraps the text to the needed width.
func wrap(words []string, width int) []string {
	text := []string{""}
	for _, w := range words {
		last := len(text) - 1
		if size(text[last])+1+size(w) <= width {
			text[last] += w + " "
		} else if size(text[last])+size(w) <= width {
			text[last] += w
		} else {
			text = append(text, w+" ")
		}
	}
	return text
}

// size is String.length.
func size(s string) int { return len(utf16.Encode([]rune(s))) }

// javaSplit is String.split for a literal separator: trailing empty strings are not included, unless the
// separator did not occur in s at all.
func javaSplit(s string, sep string) []string {
	parts := strings.Split(s, sep)
	if len(parts) == 1 {
		return parts
	}
	for len(parts) > 0 && parts[len(parts)-1] == "" {
		parts = parts[:len(parts)-1]
	}
	return parts
}
