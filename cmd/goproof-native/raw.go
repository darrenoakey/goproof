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
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The raw command verifies one unmodified .gobra file. docs/raw-cli/CONTRACT.md
// states its behavior. It shares nothing with the locked annotated-Go flow
// except the verifier and the way a report is written.

const (
	rawSchema  = "goproof-native-raw-v1"
	maxRawFile = 1 << 20 // the loader's own limit
)

var rawBoundaries = []string{
	"Experimental pure-Go verifier for a small subset of Gobra. It is trusted, not machine-checked, and is not Gobra parity.",
	"Only verdict \"proved\" is a proof, of every function with a body, for exactly the bytes with this sha256 and the integers stated in options.",
	"undecided means that nothing was established: the source may be wrong, unsupported, or too hard. It is not evidence of a bug.",
	"A refuted obligation inside or after a loop starts from any state that the invariants allow, as in Gobra. An execution need not reach it.",
	"Without a decreases clause a proof says nothing about termination.",
}

type rawOptions struct {
	Overflow bool     `json:"overflow"`
	Int32    bool     `json:"int32"`
	FromFile []string `json:"from_file"` // those that ##(..) in the file asked for
}

type rawFunction struct {
	Function  string      `json:"function"`
	Status    string      `json:"status"` // proved | refuted | undecided
	Reason    string      `json:"reason"`
	Line      int         `json:"line"`
	Column    int         `json:"column"`
	BlockedBy string      `json:"blocked_by,omitempty"`
	Model     []Parameter `json:"model,omitempty"`
	ModelKind string      `json:"model_kind,omitempty"`
}

type rawError struct {
	Kind     string `json:"kind"` // Gobra's error id
	Line     int    `json:"line"`
	Column   int    `json:"column"`
	Function string `json:"function,omitempty"`
	Message  string `json:"message"`
}

type rawReport struct {
	Schema     string        `json:"schema"`
	Tool       string        `json:"tool"`
	Backend    Backend       `json:"backend"`
	File       string        `json:"file"`
	SHA256     string        `json:"sha256"`
	Options    rawOptions    `json:"options"`
	Functions  []rawFunction `json:"functions"`
	Errors     []rawError    `json:"errors"`
	Error      string        `json:"error"`
	Boundaries []string      `json:"soundness_boundaries"`
	Verdict    string        `json:"verdict"` // proved | refuted | undecided
	ExitCode   int           `json:"exit_code"`
}

// refusedRawOptions are the options of Gobra v26.09 and of the annotated-Go
// commands that raw does not have. Naming them gives a clear answer; an option
// in neither list is refused as unknown.
var refusedRawOptions = strings.Fields(`
	assertTimeout assumeInjectivityOnInhale backend boogieExe cacheFile checkConsistency chop conditionalizePermissions config debug directory
	disableNL disablePureFunctsTerminationRequirement disableSetAxiomatization eraseGhost excludePackages experimentalFriendClauses gobraDirectory
	goify hyperMode include includePackages input logLevel mceMode module moreJoins noStreamErrors noVerify onlyFilesWithHeader packageTimeout
	parallelizeBranches parseAndTypeCheckMode parseOnly printConfig printInternal printSIFVpr printVpr projectRoot recursive requireTriggers
	respectFunctionPrePermAmounts unparse z3APIMode z3Exe c g i I p r
	dir spec goos goarch tags toolchain home cache work precision mode package-timeout deadline heap-mb nice jobs max-load-per-cpu`)

// refusedOption fails when it is set, whatever the value.
type refusedOption struct {
	name    string
	refused *string
}

func (refusedOption) String() string   { return "" }
func (refusedOption) IsBoolFlag() bool { return true } // so that no value is looked for
func (o refusedOption) Set(string) error {
	*o.refused = o.name
	return errors.New("unsupported")
}

func runRaw(args []string, stdout, stderr io.Writer) int {
	complain := func(format string, a ...any) int {
		_, _ = fmt.Fprintf(stderr, "goproof-native raw: "+format+"\n", a...)
		return 2
	}
	rep := &rawReport{Schema: rawSchema, Tool: "goproof-native", Backend: nativeBackend(), Options: rawOptions{FromFile: []string{}},
		Functions: []rawFunction{}, Errors: []rawError{}, Boundaries: rawBoundaries}
	var refused, report string
	fs := flag.NewFlagSet("raw", flag.ContinueOnError)
	fs.SetOutput(io.Discard) // errors are reported below, once
	fs.BoolVar(&rep.Options.Overflow, "overflow", false, "")
	fs.BoolVar(&rep.Options.Int32, "int32", false, "")
	fs.StringVar(&report, "report", "", "")
	limit := fs.Duration("solve-timeout", 10*time.Second, "")
	for _, name := range refusedRawOptions {
		fs.Var(refusedOption{name, &refused}, name, "")
	}
	switch err := fs.Parse(args); {
	case errors.Is(err, flag.ErrHelp):
		_, err := io.WriteString(stdout, rawUsage)
		if err != nil {
			return complain("%v", err)
		}
		return 0
	case refused != "":
		return complain("unsupported option -%s; only -overflow, -int32, -solve-timeout and -report exist", refused)
	case err != nil:
		return complain("%v", err)
	case *limit <= 0 || *limit > time.Minute:
		return complain("-solve-timeout must be above zero and at most one minute")
	case fs.NArg() == 0:
		return complain("a .gobra file is needed; see goproof-native raw -help")
	case fs.NArg() > 1:
		return complain("one file is verified at a time, and options come before it: unexpected %q", fs.Args()[1:])
	}
	rep.File = fs.Arg(0)
	if filepath.Ext(rep.File) != ".gobra" {
		return complain("%q is not a .gobra file; annotated Go packages belong to goproof-native check", rep.File)
	}
	if report != "" {
		if err := reportDestination(report, []string{rep.File}); err != nil {
			return complain("report: %v", err)
		}
	}
	verifyRaw(rep, *limit)
	// A run whose report or output is lost established nothing for its reader, so
	// the report comes first: no text may claim a proof that the exit denies.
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

const rawUsage = `usage: goproof-native raw [flags] FILE.gobra

Verify one Gobra file with the native verifier. Experimental: it supports a small
subset of Gobra and refuses the rest. Integers are unbounded unless -overflow.

  -overflow         check 64-bit integer overflow
  -int32            with -overflow, int has 32 bits
  -solve-timeout D  proof budget after loading, at most one minute (default 10s)
  -report FILE      write a JSON report

Options in the file, ##(--overflow --int32), are applied too. No other Gobra option
is supported; each is refused, never ignored.

exit status: 0 every function proved; 1 refuted, or a Gobra type error; 2 undecided
`

// verifyRaw fills in rep. The verdict starts as undecided and only complete
// evidence changes it.
func verifyRaw(rep *rawReport, limit time.Duration) {
	rep.Verdict, rep.ExitCode = "undecided", 2
	src, err := readRaw(rep.File)
	if err != nil {
		rep.Error = err.Error()
		return
	}
	rep.SHA256 = fmt.Sprintf("%x", sha256.Sum256(src))
	if err := rep.Options.readFrom(src); err != nil {
		rep.Error = err.Error()
		return
	}
	p, err := front.LoadGobraSnapshot(filepath.Base(rep.File), src, front.RawOptions{Overflow: rep.Options.Overflow, Int32: rep.Options.Int32})
	var typed *front.RawTypeErrors
	if errors.As(err, &typed) && len(typed.Diagnostics()) != 0 {
		for _, d := range typed.Diagnostics() {
			rep.Errors = append(rep.Errors, rawError{Kind: "type_error", Line: d.Position.Line, Column: d.Position.Column, Message: strings.TrimSpace(d.Message)})
		}
		rep.Verdict, rep.ExitCode = "refuted", 1
		return
	}
	if err != nil {
		rep.Error = "malformed or unsupported: " + err.Error()
		return
	}
	if len(p.Functions) == 0 {
		rep.Error = "the file has no function to prove"
		return
	}
	ctx, cancel := context.WithTimeout(context.Background(), limit)
	defer cancel()
	prover, proved := nativegobra.NewProver(p.Functions), 0
	for _, f := range p.Functions {
		out := prover.Prove(ctx, f.Name)
		r := rawFunction{Function: f.Name, Status: "undecided", Reason: out.Reason, Line: out.Position.Line, Column: out.Position.Column, BlockedBy: out.BlockedBy, ModelKind: out.AbstractModelKind}
		for _, x := range append(out.Parameters[:len(out.Parameters):len(out.Parameters)], out.AbstractModel...) {
			r.Model = append(r.Model, Parameter{Name: x.Name, Value: x.Value})
		}
		id := nativegobra.GobraError(out)
		switch {
		case out.Status == "proved":
			r.Status = "proved"
			proved++
		case out.Status == "counterexample" || out.Status == "abstract-counterexample" && id != "":
			r.Status = "refuted"
			rep.Errors = append(rep.Errors, rawError{Kind: id, Line: r.Line, Column: r.Column, Function: r.Function, Message: r.Reason})
		}
		rep.Functions = append(rep.Functions, r)
	}
	switch {
	case len(rep.Errors) != 0:
		rep.Verdict, rep.ExitCode = "refuted", 1
	case proved == len(p.Functions):
		rep.Verdict, rep.ExitCode = "proved", 0
	}
}

func readRaw(name string) ([]byte, error) {
	info, err := os.Stat(name)
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("%s is not a regular file", name)
	}
	if info.Size() > maxRawFile {
		return nil, fmt.Errorf("%s is larger than %d bytes", name, maxRawFile)
	}
	return os.ReadFile(name)
}

// Gobra v26.09 looks for this anywhere in the text (Gobra.scala).
var inFileOptions = regexp.MustCompile(`##\((.*)\)`)

// readFrom adds the options in the file to those of the command line.
func (o *rawOptions) readFrom(src []byte) error {
	for _, m := range inFileOptions.FindAllSubmatchIndex(src, -1) {
		for _, opt := range strings.Fields(string(src[m[2]:m[3]])) {
			switch opt {
			case "--overflow":
				o.Overflow = true
			case "--int32":
				o.Int32 = true
			default:
				return fmt.Errorf("line %d of the file asks for the unsupported option %s", 1+bytes.Count(src[:m[0]], []byte("\n")), opt)
			}
			o.FromFile = append(o.FromFile, opt)
		}
	}
	return nil
}

func (rep *rawReport) text() []byte {
	var b bytes.Buffer
	integers := "unbounded"
	if rep.Options.Overflow {
		integers = "64-bit, overflow checked"
		if rep.Options.Int32 {
			integers = "32-bit, overflow checked"
		}
	}
	fmt.Fprintf(&b, "goproof-native raw (experimental subset of Gobra, not parity): %s\n  sha256 %s\n  integers: %s\n", rep.File, rep.SHA256, integers)
	at, count := filepath.Base(rep.File), map[string]int{}
	for _, e := range rep.Errors {
		if e.Function == "" {
			fmt.Fprintf(&b, "  type error %s:%d:%d: %s\n", at, e.Line, e.Column, e.Message)
		}
	}
	for _, f := range rep.Functions {
		count[f.Status]++
		id := ""
		for _, e := range rep.Errors {
			if e.Function == f.Function && e.Kind != "" {
				id = e.Kind + ": "
			}
		}
		fmt.Fprintf(&b, "  %s %s %s:%d:%d: %s%s\n", f.Status, f.Function, at, f.Line, f.Column, id, f.Reason)
		if f.Status == "refuted" {
			for _, x := range f.Model {
				fmt.Fprintf(&b, "    %s = %s\n", x.Name, x.Value)
			}
		}
	}
	fmt.Fprintf(&b, "result: %s (%d proved, %d refuted, %d undecided)\n", rep.Verdict, count["proved"], count["refuted"], count["undecided"])
	return b.Bytes()
}
