package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The package command verifies one unmodified Gobra package of several files
// together with the Gobra packages it imports. docs/parity-packages/CONTRACT.md
// states its behavior. It shares the report shape of raw and nothing with the
// locked annotated-Go flow except the verifier.

const (
	// packageSchema changes with the meaning of the report. goproof-parity reads
	// one version only (nativeSchema) and refuses every other.
	packageSchema = "goproof-native-package-v2"
	maxTargets    = 1
)

var packageBoundaries = append(slicesClone(rawBoundaries),
	"A function of an imported package is proved and reported, but only the verified package decides the verdict.",
	"A caller is proved only if every function it calls was proved. This is stricter than Gobra, which trusts the contract of a callee.",
)

type packageOptions struct {
	Includes []string `json:"includes"` // as applied: those of the command line, then those of the files
	FromFile []string `json:"from_file"`
}

type packageSource struct {
	Name   string `json:"name"`
	SHA256 string `json:"sha256"`
}

type packageImport struct {
	Path  string            `json:"path"`
	Files map[string]string `json:"files"` // base name -> sha256
	Dir   string            `json:"dir"`
}

type packageFunction struct {
	Function  string      `json:"function"`
	Kind      string      `json:"kind"` // see entryKind. Always written
	Package   string      `json:"package"`
	File      string      `json:"file"`
	Status    string      `json:"status"`   // proved | contract-only | refuted | undecided
	Imported  bool        `json:"imported"` // of an imported package; File is a base name and does not tell. Always written
	Needed    bool        `json:"needed"`   // imported, and the verdict needs it proved, or its contract checked. Always written
	Reason    string      `json:"reason"`
	Line      int         `json:"line"`
	Column    int         `json:"column"`
	BlockedBy string      `json:"blocked_by,omitempty"`
	Model     []Parameter `json:"model,omitempty"`
	ModelKind string      `json:"model_kind,omitempty"`
}

// packageMember is a member that was checked and needs no proof.
type packageMember struct {
	Kind string `json:"kind"`
	Name string `json:"name"`
	File string `json:"file"`
	Line int    `json:"line"`
}

type packageError struct {
	Kind     string `json:"kind"` // Gobra's error id
	File     string `json:"file"`
	Line     int    `json:"line"`
	Column   int    `json:"column"`
	Function string `json:"function,omitempty"`
	Package  string `json:"package,omitempty"`
	Message  string `json:"message"`
}

type packageReport struct {
	sourceDir  string            // the directory of the package; not reported
	Schema     string            `json:"schema"`
	Tool       string            `json:"tool"`
	Backend    Backend           `json:"backend"`
	Target     string            `json:"target"`
	SHA256     string            `json:"sha256"` // of every source, in name order, joined
	Sources    []packageSource   `json:"sources"`
	Imports    []packageImport   `json:"imports"`
	Options    packageOptions    `json:"options"`
	Functions  []packageFunction `json:"functions"`
	Members    []packageMember   `json:"members,omitempty"`
	Errors     []packageError    `json:"errors"`
	Error      string            `json:"error"`
	Boundaries []string          `json:"soundness_boundaries"`
	Verdict    string            `json:"verdict"` // proved | refuted | undecided
	ExitCode   int               `json:"exit_code"`
}

// functionName is the name that the front end gives to a declared function or method:
// PACKAGE.NAME, PACKAGE.T.NAME, PACKAGE.(*T).NAME or PACKAGE.gpointer[T].NAME.
var functionName = regexp.MustCompile(strings.ReplaceAll(`^ID\.((ID|\(\*ID\)|gpointer\[ID\])\.)?ID$`, "ID", `[\pL_][\pL\p{Nd}_]*`))

// entryKind says what an entry of the program checks. Besides the declared functions the
// front end makes checks of its own, whose names no source can use. One that is not
// known here is a "check", so that it never passes for a function.
func entryKind(name string) string {
	for _, k := range []struct{ prefix, kind string }{{"(predicate ", "predicate"}, {"(contract of ", "contract"}, {"(proof of ", "proof"}} {
		if strings.HasPrefix(name, k.prefix) {
			return k.kind
		}
	}
	switch {
	case functionName.MatchString(name):
		return "function"
	case strings.Contains(name, ".outline@"):
		return "outline"
	}
	return "check"
}

// splitName gives the package and the rest of the name of an entry. The name of a check
// that the front end made has no package in front of it.
func splitName(name, clause string) (string, string) {
	if i := strings.IndexByte(name, '.'); i >= 0 && !strings.HasPrefix(name, "(") {
		return name[:i], name[i+1:]
	}
	return clause, name
}

func slicesClone(s []string) []string { return append([]string(nil), s...) }

// runPackage is the package command. Its shape is that of raw.
func runPackage(args []string, stdout, stderr io.Writer) int {
	complain := func(format string, a ...any) int {
		_, _ = fmt.Fprintf(stderr, "goproof-native package: "+format+"\n", a...)
		return 2
	}
	rep := &packageReport{Schema: packageSchema, Tool: "goproof-native", Backend: nativeBackend(), Options: packageOptions{FromFile: []string{}, Includes: []string{}},
		Functions: []packageFunction{}, Errors: []packageError{}, Sources: []packageSource{}, Imports: []packageImport{}, Boundaries: packageBoundaries}
	var refused, report string
	var includes []string
	fs := flag.NewFlagSet("package", flag.ContinueOnError)
	fs.SetOutput(io.Discard) // errors are reported below, once
	// The package lane proves with unbounded integers only. -overflow and -int32
	// are refused by name rather than ignored.
	fs.Var(refusedOption{"overflow", &refused}, "overflow", "")
	fs.Var(refusedOption{"int32", &refused}, "int32", "")
	fs.StringVar(&report, "report", "", "")
	fs.Var(&includeList{&includes}, "I", "")
	limit := fs.Duration("solve-timeout", 10*time.Second, "")
	for _, name := range refusedPackageOptions {
		fs.Var(refusedOption{name, &refused}, name, "")
	}
	switch err := fs.Parse(args); {
	case errors.Is(err, flag.ErrHelp):
		if _, err := io.WriteString(stdout, packageUsage); err != nil {
			return complain("%v", err)
		}
		return 0
	case refused != "":
		return complain("unsupported option --%s; only -I, -solve-timeout and -report exist (integers are unbounded)", refused)
	case err != nil:
		return complain("%v", err)
	case *limit <= 0 || *limit > time.Minute:
		return complain("-solve-timeout must be above zero and at most one minute")
	case fs.NArg() == 0:
		return complain("a .gobra file or a directory is needed; see goproof-native package -help")
	case fs.NArg() > maxTargets:
		return complain("one target is verified at a time, and options come before it: unexpected %q", fs.Args()[1:])
	}
	// An empty list, never null: the report says which include directories applied.
	rep.Options.Includes = append([]string{}, includes...)
	rep.Target = fs.Arg(0)
	verifyPackage(rep, *limit)
	// The report may overwrite no input: the files of the package, named before
	// loading, and those of its imports, named by the loader. A report that
	// would is not written at all, whatever else was found.
	inputs := make([]string, 0, len(rep.Sources)+8*len(rep.Imports))
	for _, n := range sourceNames(rep.Sources) {
		inputs = append(inputs, filepath.Join(rep.sourceDir, n))
	}
	for _, i := range rep.Imports {
		for n := range i.Files {
			inputs = append(inputs, filepath.Join(i.Dir, n))
		}
	}
	if report != "" {
		refuse := reportDestination(report, inputs)
		// A package imports what sits below its include directories, and a
		// package that could not be loaded has named none of them: no report
		// ever replaces an existing Gobra file.
		if info, err := os.Stat(report); refuse == nil && err == nil && info.Mode().IsRegular() && strings.HasSuffix(report, ".gobra") {
			refuse = fmt.Errorf("report destination would replace the Gobra file %s", report)
		}
		if refuse != nil {
			report = ""
			rep.Error, rep.Verdict, rep.ExitCode = "report: "+refuse.Error(), "undecided", 2
			rep.Functions, rep.Errors = nil, nil
		}
	}
	save := func() {
		if report == "" {
			return
		}
		if err := writeReport(report, rep); err != nil {
			rep.Error, rep.Verdict, rep.ExitCode = "report: "+err.Error(), "undecided", 2
		}
	}
	save()
	if _, err := stdout.Write(rep.text()); err != nil {
		rep.Error, rep.Verdict, rep.ExitCode = err.Error(), "undecided", 2
		save()
	}
	if rep.Error != "" {
		complain("%s", rep.Error)
	} else if rep.ExitCode == 2 {
		complain("not every function was decided")
	}
	return rep.ExitCode
}

// refusedPackageOptions are the options of Gobra v26.09 and of the other
// commands that package does not have, without -I, which it has.
var refusedPackageOptions = slicesFilter(refusedRawOptions, func(n string) bool { return n != "I" })

func slicesFilter(s []string, keep func(string) bool) []string {
	var out []string
	for _, x := range s {
		if keep(x) {
			out = append(out, x)
		}
	}
	return out
}

// includeList collects a repeated -I flag.
type includeList struct{ dst *[]string }

func (l *includeList) String() string { return "" }
func (l *includeList) Set(v string) error {
	if v == "" {
		return errors.New("empty include directory")
	}
	*l.dst = append(*l.dst, v)
	return nil
}

const packageUsage = `usage: goproof-native package [flags] TARGET

Verify one Gobra package with the native verifier: a .gobra file, or every
.gobra file of a directory, together with the Gobra packages it imports below
-I. It is experimental: it supports a small subset of Gobra and refuses the
rest. Integers are unbounded.

  -I DIR            a directory below which import paths resolve; repeatable
  -solve-timeout D  proof budget after loading, at most one minute (default 10s)
  -report FILE      write a JSON report

Integers are unbounded, as in Gobra: -overflow and -int32 are refused. A -I PATH
in the files, ##( .. ), is applied too, relative to the directory of the file.
No other Gobra option is supported; each is refused, never ignored.

exit status: 0 every function of the package proved; 1 refuted, or a Gobra type
error; 2 undecided
`

// verifyPackage fills in rep. The verdict starts as undecided and only complete
// evidence changes it.
func verifyPackage(rep *packageReport, limit time.Duration) {
	rep.Verdict, rep.ExitCode = "undecided", 2
	sources, dir, err := readPackageTarget(rep.Target)
	if err != nil {
		rep.Error = err.Error()
		return
	}
	for _, s := range sources {
		rep.Sources = append(rep.Sources, packageSource{Name: s.Name, SHA256: fmt.Sprintf("%x", sha256.Sum256(s.Src))})
	}
	if err := rep.Options.readFrom(sources, dir); err != nil {
		rep.Error = err.Error()
		return
	}
	p, err := front.LoadGobraPackage(sources, front.PackageOptions{Include: rep.Options.Includes})
	var parsed *front.RawParseErrors
	if errors.As(err, &parsed) && len(parsed.Diagnostics()) != 0 {
		for _, d := range parsed.Diagnostics() {
			rep.Errors = append(rep.Errors, packageError{Kind: "parser_error", File: filepath.Base(d.Position.Filename), Line: d.Position.Line, Column: d.Position.Column, Message: strings.TrimSpace(d.Message)})
		}
		rep.Verdict, rep.ExitCode = "refuted", 1
		return
	}
	var typed *front.RawTypeErrors
	if errors.As(err, &typed) && len(typed.Diagnostics()) != 0 {
		for _, d := range typed.Diagnostics() {
			rep.Errors = append(rep.Errors, packageError{Kind: "type_error", File: filepath.Base(d.Position.Filename), Line: d.Position.Line, Column: d.Position.Column, Message: strings.TrimSpace(d.Message)})
		}
		rep.Verdict, rep.ExitCode = "refuted", 1
		return
	}
	if err != nil {
		rep.Error = "malformed or unsupported: " + err.Error()
		return
	}
	for _, i := range p.Imports {
		files := map[string]string{}
		for _, n := range i.Files {
			files[n] = sourceSHA(i.Dir, n)
		}
		rep.Imports = append(rep.Imports, packageImport{Path: i.Path, Dir: i.Dir, Files: files})
	}
	for _, m := range p.Members {
		rep.Members = append(rep.Members, packageMember{Kind: m.Kind, Name: m.Name, File: filepath.Base(m.Position.Filename), Line: m.Position.Line})
	}
	if len(p.Functions)+len(p.Outside) == 0 && !p.NoFunction {
		rep.Error = "the package has no function to prove"
		return
	}
	// A function outside the fragment is undecided, with its reason, and is
	// never proved. One of the verified package keeps the package undecided.
	prover, own, ownTotal, missing := nativegobra.NewProver(p.Functions), 0, 0, 0
	for _, o := range p.Outside {
		if !o.Imported {
			ownTotal++
		} else if o.Needed {
			missing++
		}
		pkg, name := splitName(o.Name, o.Package)
		rep.Functions = append(rep.Functions, packageFunction{Function: name, Kind: entryKind(o.Name), Package: pkg, File: filepath.Base(o.Position.Filename), Imported: o.Imported, Needed: o.Imported && o.Needed, Status: "undecided", Reason: "outside the package fragment: " + o.Reason, Line: o.Position.Line, Column: o.Position.Column})
	}
	ctx, cancel := context.WithTimeout(context.Background(), limit)
	defer cancel()
	for _, f := range p.Functions {
		out := prover.Prove(ctx, f.Name)
		file := filepath.Base(f.Position.Filename)
		pkg, name := splitName(f.Name, p.Package)
		r := packageFunction{Function: name, Kind: entryKind(f.Name), Package: pkg, File: file, Imported: f.Imported, Needed: f.Imported && f.Needed, Status: "undecided", Reason: out.Reason, Line: out.Position.Line, Column: out.Position.Column, BlockedBy: out.BlockedBy, ModelKind: out.AbstractModelKind}
		for _, x := range append(out.Parameters[:len(out.Parameters):len(out.Parameters)], out.AbstractModel...) {
			r.Model = append(r.Model, Parameter{Name: x.Name, Value: x.Value})
		}
		id := nativegobra.GobraError(out)
		ours := !f.Imported
		if ours {
			ownTotal++
		} else if f.Needed && out.Status != "proved" {
			missing++
		}
		switch {
		case out.Status == "proved" && f.ContractOnly:
			r.Status = "contract-only"
			r.Reason = "no checked body calls it: its contract was checked, its body was not"
		case out.Status == "proved":
			r.Status = "proved"
			if ours {
				own++
			}
		case out.Status == "counterexample" || out.Status == "abstract-counterexample" && id != "":
			r.Status = "refuted"
			if ours {
				rep.Errors = append(rep.Errors, packageError{Kind: id, Line: r.Line, Column: r.Column, Function: r.Function, Package: r.Package, File: file, Message: r.Reason})
			}
		}
		rep.Functions = append(rep.Functions, r)
	}
	rep.Verdict, rep.ExitCode = packageVerdict(len(rep.Errors), own, ownTotal, missing, len(p.Outside), p.NoFunction)
}

// packageVerdict is proved only if every function of the package is. A package
// without one needs the word of the loader that it checked all the rest, and
// nothing may have been refused, not even in an import. missing counts what an
// imported package needs for the verdict and has not proved.
func packageVerdict(errors, proved, own, missing, outside int, noFunction bool) (string, int) {
	switch {
	case errors != 0:
		return "refuted", 1
	case proved != own || missing != 0:
	case own != 0, noFunction && outside == 0:
		return "proved", 0
	}
	return "undecided", 2
}

// sourceSHA is the sha256 of one file of an imported package, read again after
// the loader: a report names the bytes, so it must not trust a name alone.
func sourceSHA(dir, name string) string {
	b, err := os.ReadFile(filepath.Join(dir, name))
	if err != nil {
		return ""
	}
	return fmt.Sprintf("%x", sha256.Sum256(b))
}

// readPackageTarget lists the files of the package that target names: from a
// file, that file alone, as Gobra's regressions harness verifies one file; from
// a directory, every .gobra file in it, as its package tests verify a directory.
// It returns the directory too, for the -I options of the files.
func readPackageTarget(target string) ([]front.PackageSource, string, error) {
	info, err := os.Stat(target)
	if err != nil {
		return nil, "", err
	}
	if !info.IsDir() && !info.Mode().IsRegular() {
		return nil, "", fmt.Errorf("%s is neither a file nor a directory", target)
	}
	if info.Mode().IsRegular() && filepath.Ext(target) != ".gobra" {
		return nil, "", fmt.Errorf("%q is not a .gobra file; annotated Go packages belong to goproof-native check", target)
	}
	if info.Mode().IsRegular() {
		src, err := os.ReadFile(target)
		if err != nil {
			return nil, "", err
		}
		name := filepath.Base(target)
		if _, err := front.GobraPackageClause(name, src); err != nil {
			return nil, "", err
		}
		return []front.PackageSource{{Name: name, Src: src}}, filepath.Dir(target), nil
	}
	sources, _, err := front.ReadGobraDir(target)
	if err != nil {
		return nil, "", err
	}
	if len(sources) == 0 {
		return nil, "", fmt.Errorf("%s holds no Gobra package", target)
	}
	return sources, target, nil
}

// readFrom adds the options in the files to those of the command line, as raw
// reads them. A -I in a file is one option whose directory is the next field,
// as Gobra reads it (`##(-I ./)`); it is relative to the directory of the
// file. The hyper options are accepted and named in from_file, since Gobra reads
// them (Gobra.scala:266-294): the loader types low, lowContext and rel under the
// mode that the package asks for and keeps every such package undecided
// (raw_fe_hyper.go); ignoring the option would be a false proof. Every other
// option is refused as on the command line, by its text.
func (o *packageOptions) readFrom(sources []front.PackageSource, dir string) error {
	for _, s := range sources {
		hyper, err := front.InFileOptions(s.Name, s.Src, func(path string) {
			if !filepath.IsAbs(path) {
				path = filepath.Join(dir, path)
			}
			o.Includes = append(o.Includes, path)
			o.FromFile = append(o.FromFile, "-I")
		})
		if err != nil {
			return err
		}
		if hyper.Mode != "" {
			// The survey checks that every option token of ##(...) was applied, by
			// its bare name; the mode itself stands in the refusal (r.Error).
			o.FromFile = append(o.FromFile, "--hyperMode")
		}
		if hyper.Experimental {
			o.FromFile = append(o.FromFile, "--enableExperimentalHyperFeatures")
		}
	}
	return nil
}

func (rep *packageReport) text() []byte {
	var b bytes.Buffer
	integers := "unbounded"
	fmt.Fprintf(&b, "goproof-native package (experimental subset of Gobra, not parity): %s\n  files: %s\n  integers: %s\n", rep.Target, strings.Join(sourceNames(rep.Sources), ", "), integers)
	for _, e := range rep.Errors {
		fmt.Fprintf(&b, "  %s error %s:%d:%d: %s\n", e.Kind, e.File, e.Line, e.Column, e.Message)
	}
	count := map[string]int{}
	for _, f := range rep.Functions {
		count[f.Status]++
		id := ""
		for _, e := range rep.Errors {
			if e.Function == f.Function && e.Package == f.Package && e.Kind != "" {
				id = e.Kind + ": "
			}
		}
		fmt.Fprintf(&b, "  %s %s.%s %s:%d:%d: %s%s\n", f.Status, f.Package, f.Function, f.File, f.Line, f.Column, id, f.Reason)
		if f.Status == "refuted" {
			for _, x := range f.Model {
				fmt.Fprintf(&b, "    %s = %s\n", x.Name, x.Value)
			}
		}
	}
	contracts := ""
	if n := count["contract-only"]; n != 0 {
		contracts = fmt.Sprintf(", %d imported contracts", n)
	}
	fmt.Fprintf(&b, "result: %s (%d proved, %d refuted, %d undecided%s)\n", rep.Verdict, count["proved"], count["refuted"], count["undecided"], contracts)
	return b.Bytes()
}

func sourceNames(s []packageSource) []string {
	out := make([]string, len(s))
	for i, x := range s {
		out[i] = x.Name
	}
	sort.Strings(out)
	return out
}
