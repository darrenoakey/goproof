package front

import (
	"errors"
	"fmt"
	"go/token"
	"regexp"
	"slices"
	"strings"
)

// Import errors, as docs/parity-lanes/flow/SEMANTICS.md lists them. Gobra reports
// all of them at the import. Which others it reports as well depends on how far
// it got, so the kinds are kept apart.

// RawParseErrors reports what Gobra calls a parser_error. A syntax error is never
// reported this way: the loaders cannot tell one from a construct they lack.
type RawParseErrors struct{ issues []RawTypeDiagnostic }

func (e *RawParseErrors) Error() string {
	return fmt.Sprintf("%s: native front: %d parser error(s): %s", e.issues[0].Position, len(e.issues), e.issues[0].Message)
}

// Diagnostics returns every error with its site.
func (e *RawParseErrors) Diagnostics() []RawTypeDiagnostic { return slices.Clone(e.issues) }

// pkgUnresolved is an import path that names no package: there is no directory,
// or no file in it, or its files have different package clauses.
type pkgUnresolved struct{ why string }

func (e *pkgUnresolved) Error() string { return e.why }

// pkgBroken is a package that has an import, at any depth, that is unresolved or
// part of a cycle. Gobra does not type such a package nor one that imports it.
type pkgBroken struct {
	parse, types []RawTypeDiagnostic // at the imports of the package itself
}

func (e *pkgBroken) Error() string { return "an import of the package has an error" }

// rejected is the error that the verified package is rejected with. The errors of
// the parser come first, and then Gobra stops.
func (e *pkgBroken) rejected() error {
	if len(e.parse) != 0 {
		return &RawParseErrors{issues: e.parse}
	}
	return &RawTypeErrors{issues: e.types}
}

// take files err, the error of one import, or returns it if the import was not
// understood. A missing package without a qualifier is an error of the parser, which
// asks for the qualifier.
func (e *pkgBroken) take(at token.Position, qualifier string, err error) error {
	var none *pkgUnresolved
	var below *pkgBroken
	issue := RawTypeDiagnostic{Position: at, Message: err.Error()}
	switch {
	case errors.As(err, &none) && qualifier == "":
		e.parse = append(e.parse, issue)
	case errors.As(err, &none), errors.As(err, &below):
		e.types = append(e.types, issue)
	default:
		return err
	}
	return nil
}

// resolve loads the packages that p imports. It returns a *pkgBroken only if
// every import was understood; any other error refuses the package.
func (L *pkgLoader) resolve(p *pkgPackage) error {
	broken := &pkgBroken{}
	for _, f := range p.files {
		for _, imp := range f.imports {
			q, err := L.imported(imp.path)
			if err != nil {
				if err := broken.take(p.at(imp.pos), imp.name, err); err != nil {
					return err
				}
				continue
			}
			imp.pkg = q
			if imp.name == "" {
				imp.name = q.name
			}
			if imp.name == "." {
				f.dots = append(f.dots, imp)
			} else {
				f.named[imp.name] = append(f.named[imp.name], imp)
			}
			if len(q.issues) != 0 {
				p.issues = append(p.issues, RawTypeDiagnostic{Position: p.at(imp.pos), Message: fmt.Sprintf("import %q: package %s has type errors: %s", imp.path, q.name, q.issues[0].Message)})
			}
		}
	}
	if len(broken.parse)+len(broken.types) != 0 {
		return broken
	}
	return nil
}

// unsure reports whether a package that f imports without a qualifier has errors.
// They are reported at the import, and a name that is not found may be one of its.
func (f *pkgFile) unsure() bool {
	return slices.ContainsFunc(f.dots, func(i *pkgImport) bool { return len(i.pkg.issues) != 0 })
}

// gobraStubs are the directories of src/main/resources/stubs in Gobra v26.09. It
// looks for a path there after the include directories.
var gobraStubs = []string{"bytes", "encoding", "encoding/binary", "errors", "fmt", "net", "strconv", "strings", "sync", "time"}

// gobraImportPath admits a relative path of plain names with single slashes. A
// directory testdata holds no files of a package for Gobra.
func gobraImportPath(text string) bool {
	if len(text) < 3 || text[0] != '"' || text[len(text)-1] != '"' {
		return false
	}
	for _, e := range strings.Split(text[1:len(text)-1], "/") {
		if e == "" || e[0] == '.' || e == "testdata" || strings.Trim(e, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-.") != "" {
			return false
		}
	}
	return true
}

var inFileOptions = regexp.MustCompile(`##\((.*)\)`)

// InFileIncludes reads the option comments of a file, ##(..), as Gobra does. It
// returns the directories of -I as they are written; they are relative to the file.
// Every other option is an error: none is known to change nothing.
func InFileIncludes(name string, src []byte) (dirs []string, err error) {
	for _, m := range inFileOptions.FindAllSubmatchIndex(src, -1) {
		line := 1 + strings.Count(string(src[:m[0]]), "\n")
		options := strings.Fields(string(src[m[2]:m[3]]))
		for i := 0; i < len(options); i += 2 {
			if options[i] != "-I" {
				return nil, fmt.Errorf("line %d of %s asks for the unsupported option %s", line, name, options[i])
			}
			if i+1 == len(options) || strings.HasPrefix(options[i+1], "-") {
				return nil, fmt.Errorf("line %d of %s asks for -I without a directory", line, name)
			}
			dirs = append(dirs, options[i+1])
		}
	}
	return dirs, nil
}
