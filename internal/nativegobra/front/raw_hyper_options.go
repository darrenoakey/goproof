package front

import (
	"bytes"
	"fmt"
	"regexp"
	"slices"
	"strings"
)

// The hyper properties options that a file may ask for in its ##(...) comment, as
// Gobra reads them (Config.scala:508-509): --hyperMode <mode> and
// --enableExperimentalHyperFeatures. Gobra merges the options of the files of a
// package and refuses two that differ (Config.scala:585, 673); so does HyperOptions.
//
// The modes are those of Config.scala:120-141. A file without the option is off,
// the default (Config.scala:73).

// HyperOptions is the hyper mode and the experimental flag that a package asks for.
type HyperOptions struct {
	Mode         string // on, extended, off, noMajor or "" (off, the default)
	Experimental bool
}

// HyperModes are the names that Gobra's Hyper.withName accepts, in its order.
var HyperModes = []string{"on", "extended", "off", "noMajor"}

const hyperExperimentalOption = "--enableExperimentalHyperFeatures"

// HyperExtended reports whether rel expressions are typed: hyperMode extended and the
// experimental flag (GhostExprTyping.scala:133-135).
func (h HyperOptions) HyperExtended() bool {
	return h.Mode == "extended" && h.Experimental
}

var inFileOptions = regexp.MustCompile(`##\((.*)\)`)

// InFileOptions reads every ##(...) option of one file. include is called for each
// -I with its directory, relative to nothing; the others are returned. An option that
// is not -I, --hyperMode or --enableExperimentalHyperFeatures is an error, as Gobra
// refuses one that it does not know.
func InFileOptions(name string, src []byte, include func(dir string)) (HyperOptions, error) {
	var hyper HyperOptions
	seen := map[string]bool{}
	for _, m := range inFileOptions.FindAllSubmatchIndex(src, -1) {
		line := 1 + bytes.Count(src[:m[0]], []byte("\n"))
		opts := strings.Fields(string(src[m[2]:m[3]]))
		for i := 0; i < len(opts); i++ {
			opt := opts[i]
			switch opt {
			case "-I":
				if i+1 >= len(opts) || strings.HasPrefix(opts[i+1], "-") {
					return hyper, fmt.Errorf("line %d of %s asks for -I without a directory", line, name)
				}
				i++
				if include != nil {
					include(opts[i])
				}
			case "--hyperMode":
				if i+1 >= len(opts) || strings.HasPrefix(opts[i+1], "-") {
					return hyper, fmt.Errorf("line %d of %s asks for --hyperMode without a mode", line, name)
				}
				i++
				mode := opts[i]
				if !slices.Contains(HyperModes, mode) {
					return hyper, fmt.Errorf("line %d of %s asks for the unknown hyper mode %s", line, name, mode)
				}
				if seen["mode"] && hyper.Mode != mode {
					return hyper, fmt.Errorf("line %d of %s asks for hyper mode %s after %s; the files of a package must agree", line, name, mode, hyper.Mode)
				}
				seen["mode"], hyper.Mode = true, mode
			case hyperExperimentalOption:
				hyper.Experimental = true
			default:
				return hyper, fmt.Errorf("line %d of %s asks for the unsupported option %s", line, name, opt)
			}
		}
	}
	return hyper, nil
}
