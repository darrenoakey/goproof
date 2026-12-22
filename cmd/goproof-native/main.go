// Command goproof-native is the experimental all-Go GoProof preview.
//
//	goproof-native [check] [flags]   prove the locked obligations of -dir PKG
//	goproof-native gate [flags]      go build the proved snapshot and prove it concurrently
//	goproof-native lock [flags]      pin the contracts of -dir PKG (not a proof)
//	goproof-native raw [flags] FILE  prove one unmodified .gobra file
//	goproof-native package [flags] TARGET
//	                                 prove one unmodified .gobra package with its imports
//
// There is no JVM, Gobra, Viper or Z3 backend and no fallback to one.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"time"

	"github.com/darrenoakey/goproof/internal/gateinput"
	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

type options struct {
	dir, spec, report string
	target            gateinput.Target
}

// historicalFlags are options of the JVM-backed `goproof` wrapper. They are
// accepted only with the value that already describes native behavior; any
// other value is refused as unsupported instead of being silently ignored.
var historicalFlags = []struct{ name, accept, why string }{
	{"toolchain", "", "no JVM Gobra/Viper/Z3 toolchain exists in the native preview"},
	{"home", "", "no JVM toolchain home exists in the native preview"},
	{"cache", "", "no proof cache; every obligation is proved on every run"},
	{"work", "", "no staged JVM prover package; the proof reads the in-memory snapshot"},
	{"precision", "full", "only full (prove every obligation, no cache, no audit-only mode)"},
	{"mode", "enforce", "only enforce (every non-proof fails the command)"},
	{"overflow", "true", "integer overflow is always checked"},
	{"package-timeout", "", "use -solve-timeout"},
	{"deadline", "", "no prover process to kill; use -solve-timeout"},
	{"heap-mb", "", "no JVM heap"},
	{"nice", "", "no separate prover process"},
	{"jobs", "", "obligations are proved sequentially in-process"},
	{"max-load-per-cpu", "", "proving is never deferred"},
}

type historicalFlag struct {
	accept, why string
	boolean     bool
}

func (h *historicalFlag) String() string {
	if h == nil {
		return ""
	}
	return h.accept
}

func (h *historicalFlag) Set(v string) error {
	if v != h.accept {
		return fmt.Errorf("unsupported by goproof-native: %s", h.why)
	}
	return nil
}

func (h *historicalFlag) IsBoolFlag() bool { return h.boolean }

func main() { os.Exit(run(os.Args[1:], os.Stdout, os.Stderr)) }

func run(args []string, stdout, stderr io.Writer) int {
	command := "check"
	if len(args) > 0 {
		switch args[0] {
		case "raw":
			return runRaw(args[1:], stdout, stderr)
		case "package":
			return runPackage(args[1:], stdout, stderr)
		case "check", "gate", "lock":
			command, args = args[0], args[1:]
		case "version", "doctor":
			if len(args) != 1 {
				_, _ = fmt.Fprintf(stderr, "usage: goproof-native %s\n", args[0])
				return 2
			}
			f := printNativeVersion
			if args[0] == "doctor" {
				f = doctor
			}
			if err := f(stdout); err != nil {
				_, _ = fmt.Fprintln(stderr, err)
				return 2
			}
			return 0
		case "setup", "uninstall":
			_, _ = fmt.Fprintf(stderr, "goproof-native: unsupported: %q is a historical JVM toolchain command; the native preview has no toolchain and no fallback\n", args[0])
			return 2
		}
	}
	fs := flag.NewFlagSet("goproof-native "+command, flag.ContinueOnError)
	fs.SetOutput(stderr)
	fs.Usage = func() {
		_, _ = fmt.Fprintln(stderr, "usage: goproof-native [check|gate|lock|raw|doctor|version] [flags]\n"+
			"  check (default)  prove the locked obligations of -dir\n"+
			"  gate             go build the proved source snapshot concurrently with the proof\n"+
			"  lock             pin the contracts (not a proof)\n"+
			"  raw              prove one Gobra file; see goproof-native raw -help\n"+
			"  doctor           run built-in pure-Go positive/negative proof controls\n"+
			"  version          print verifier and solver versions\n"+
			"Experimental finite scalar proof, with no JVM or native solver executable. Not Gobra parity.\n"+
			"Flags marked UNSUPPORTED belong to the historical JVM wrapper and are refused.")
		fs.PrintDefaults()
	}
	var o options
	var tags string
	fs.StringVar(&o.dir, "dir", ".", "package directory")
	fs.StringVar(&o.spec, "spec", "", "locked spec manifest (default DIR/goproof.spec.json)")
	fs.StringVar(&o.report, "report", "", "write the structured JSON report here (check and gate only)")
	fs.StringVar(&o.target.GOOS, "goos", "", "GOOS (default: go env GOOS)")
	fs.StringVar(&o.target.GOARCH, "goarch", "", "GOARCH (default: go env GOARCH)")
	fs.StringVar(&tags, "tags", "", "comma-separated build tags")
	limit := fs.Duration("solve-timeout", 10*time.Second, "cumulative proof budget after loading the source, at most one minute")
	for _, h := range historicalFlags {
		label := "UNSUPPORTED (historical JVM wrapper): " + h.why
		if h.accept != "" {
			label += "; accepted value: " + h.accept
		}
		fs.Var(&historicalFlag{accept: h.accept, why: h.why, boolean: h.accept == "true"}, h.name, label)
	}
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() != 0 || *limit <= 0 || *limit > time.Minute {
		fs.Usage()
		return 2
	}
	if command == "lock" && o.report != "" {
		_, _ = fmt.Fprintln(stderr, "goproof-native: unsupported: lock writes the manifest, not a proof report; drop -report")
		return 2
	}
	if tags != "" {
		o.target.Tags = strings.Split(tags, ",")
	}
	if o.spec == "" {
		o.spec = filepath.Join(o.dir, "goproof.spec.json")
	}
	if command == "lock" {
		return lockNative(o, stdout, stderr)
	}
	if o.report != "" {
		if err := reportDestination(o.report, []string{o.spec, filepath.Join(o.dir, "go.mod"), filepath.Join(o.dir, "go.sum"), filepath.Join(o.dir, "go.work")}); err != nil {
			_, _ = fmt.Fprintln(stderr, "goproof-native: report:", err)
			return 2
		}
	}
	return checkNative(o, *limit, command == "gate", stdout, stderr)
}

// The finite preview uses its own host Go importer. A cross-toolchain or
// target could supply different standard library constants or declarations.
func (o *options) selectHostTarget() error {
	cmd := exec.Command("go", "env", "GOOS", "GOARCH", "GOVERSION")
	cmd.Dir = o.dir
	cmd.Env = append(os.Environ(), "GOFLAGS=")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("read host Go target: %w", err)
	}
	actual := strings.Fields(string(out))
	if len(actual) != 3 || actual[2] != runtime.Version() {
		return unsupported("use the same Go version to build and run the verifier (built with %s)", runtime.Version())
	}
	if o.target.GOOS == "" {
		o.target.GOOS = actual[0]
	}
	if o.target.GOARCH == "" {
		o.target.GOARCH = actual[1]
	}
	if o.target.GOOS != runtime.GOOS || o.target.GOARCH != runtime.GOARCH {
		return unsupported("native preview verifies only its runtime host target (%s/%s)", runtime.GOOS, runtime.GOARCH)
	}
	return nil
}

// errUnsupported marks a refusal of input the preview does not model. It is
// reported as verdict "unsupported" with exit 2, never as a proof.
var errUnsupported = errors.New("unsupported")

func unsupported(format string, a ...any) error {
	return fmt.Errorf("%w: "+format, append([]any{errUnsupported}, a...)...)
}

var idRE = regexp.MustCompile(`^[A-Za-z0-9_-]+$`)

// failure is a stop before (or instead of) proving: the exit code, verdict and
// cause that the report and the command both carry.
type failure struct {
	code    int
	verdict string
	err     error
}

// analysis is the audited, lowered view that lock and check share.
type analysis struct {
	src      *gateinput.Source
	manifest *gateinput.Manifest
	program  *front.Program
	findings []gateinput.Finding
}

// analyze loads exactly the build-selected source, audits the manifest and
// lowers every obligation. snap, when non-nil, records the bytes proved.
func analyze(o *options, lock bool, snap *Snapshot, loaded func(*gateinput.Source)) (*analysis, *failure) {
	stop := func(code int, verdict string, err error) (*analysis, *failure) {
		return nil, &failure{code, verdict, err}
	}
	if err := o.selectHostTarget(); err != nil {
		if errors.Is(err, errUnsupported) {
			return stop(2, "unsupported", err)
		}
		return stop(2, "error", err)
	}
	var a analysis
	data, err := os.ReadFile(o.spec)
	if err != nil {
		return stop(2, "error", err)
	}
	if snap != nil {
		snap.Manifest = o.spec
		snap.ManifestSHA256 = digest(data)
	}
	if a.manifest, err = gateinput.ParseManifest(o.spec, data); err != nil {
		return stop(2, "error", err)
	}
	if a.src, err = gateinput.LoadSource(o.dir, o.target); err != nil {
		return stop(2, "error", err)
	}
	requirements := filepath.Join(filepath.Dir(o.spec), a.manifest.Requirements)
	reqSHA, reqErr := fileDigest(requirements)
	if snap != nil {
		snap.Files = snapshotFiles(a.src)
		snap.ForeignFiles = a.src.ForeignFiles
		snap.GoVersion, snap.CgoEnabled = a.src.GoVersion, a.src.CgoEnabled
		snap.Requirements, snap.RequirementsSHA256 = requirements, reqSHA
		if reqErr != nil {
			snap.RequirementsSHA256 = ""
		}
	}
	if o.report != "" {
		var paths []string
		paths = append(paths, o.spec, requirements)
		for _, file := range a.src.Order {
			paths = append(paths, filepath.Join(a.src.Dir, file))
		}
		if err := reportDestination(o.report, paths); err != nil {
			return &a, &failure{2, "report-conflict", err}
		}
	}
	if loaded != nil {
		loaded(a.src)
	}
	if a.findings = gateinput.AuditPinned(a.src, a.manifest, reqSHA, reqErr, lock); len(a.findings) != 0 {
		return &a, &failure{1, "audit-failed", fmt.Errorf("locked specification audit failed")}
	}
	if a.src.ForeignFiles {
		return &a, &failure{2, "unsupported", unsupported("selected foreign source or object files")}
	}
	if len(a.manifest.Obligations) == 0 || len(a.manifest.Assumptions) != 0 || len(a.src.PackageSpec) != 0 {
		return &a, &failure{2, "unsupported", unsupported("requires obligations and permits no assumptions or package-level specifications")}
	}
	p, err := front.LoadFilesForVersion(a.src.Files, o.target.GOARCH, a.src.GoVersion)
	if err != nil {
		return &a, &failure{2, "unsupported", err}
	}
	a.program = p
	functions := make(map[string]bool, len(p.Functions))
	for _, f := range p.Functions {
		functions[f.Name] = true
	}
	for _, obligation := range a.manifest.Obligations {
		if !idRE.MatchString(obligation.ID) {
			a.findings = append(a.findings, gateinput.Finding{Kind: "bad-id", ID: obligation.ID, Func: obligation.Func, Detail: "obligation IDs must match " + idRE.String()})
			return &a, &failure{1, "audit-failed", fmt.Errorf("invalid obligation ID %q", obligation.ID)}
		}
		if !functions[obligation.Func] {
			return &a, &failure{2, "unsupported", fmt.Errorf("obligation %s did not lower", obligation.ID)}
		}
	}
	return &a, nil
}

func printFindings(w io.Writer, findings []gateinput.Finding) {
	for _, finding := range findings {
		_, _ = fmt.Fprintf(w, "%s %s %s: %s\n", finding.Kind, finding.ID, finding.Func, finding.Detail)
	}
}

func lockNative(o options, stdout, stderr io.Writer) int {
	a, stop := analyze(&o, true, nil, nil)
	if stop != nil {
		if a != nil {
			printFindings(stderr, a.findings)
		}
		_, _ = fmt.Fprintln(stderr, "goproof-native:", stop.err)
		return stop.code
	}
	if _, err := gateinput.Lock(a.src, a.manifest, o.spec); err != nil {
		_, _ = fmt.Fprintln(stderr, "goproof-native:", err)
		return 1
	}
	if _, err := fmt.Fprintf(stdout, "locked %d obligation(s) in %s (not a proof)\n", len(a.manifest.Obligations), o.spec); err != nil {
		_, _ = fmt.Fprintln(stderr, "goproof-native:", err)
		return 2
	}
	return 0
}

// checkNative proves the snapshot and, for the gate, compiles the same
// snapshot concurrently. The report is written for every outcome after flag
// parsing, so a stale report can never stand in for this run.
func checkNative(o options, limit time.Duration, gate bool, stdout, stderr io.Writer) int {
	start := time.Now()
	command := "check"
	if gate {
		command = "gate"
	}
	rep := &Report{Schema: reportSchema, Tool: "goproof-native", Command: command, Backend: nativeBackend(), Dir: o.dir,
		Target: o.target, Precision: "full", Mode: "enforce", Snapshot: &Snapshot{},
		Findings: []gateinput.Finding{}, Results: []*Result{}, Assumptions: []gateinput.Assumption{}, Boundaries: Boundaries}

	var wg sync.WaitGroup
	var buildErr error
	startBuild := func(src *gateinput.Source) {
		if !gate {
			return
		}
		dir, overlay, err := stageOverlay(src)
		if err != nil {
			buildErr = err
			return
		}
		target := o.target // already resolved by analyze
		wg.Add(1)
		go func() {
			defer wg.Done()
			b := goBuild(src, target, overlay)
			if err := os.RemoveAll(dir); err != nil {
				b.Output = strings.TrimSpace(b.Output + "\nremove snapshot overlay: " + err.Error())
			}
			rep.Build = b
		}()
	}
	a, stop := analyze(&o, false, rep.Snapshot, startBuild)
	rep.Target = o.target
	if a != nil {
		rep.Dir, rep.Package = a.src.Dir, a.src.Name
		rep.Findings = append(rep.Findings, a.findings...)
		rep.Assumptions = append(rep.Assumptions, a.manifest.Assumptions...)
		for _, obligation := range a.manifest.Obligations {
			rep.Results = append(rep.Results, &Result{ID: obligation.ID, Func: obligation.Func, Status: "not-run"})
		}
	}
	rep.Timing.AuditSeconds = time.Since(start).Seconds()
	code := 0
	if stop != nil {
		printFindings(stderr, rep.Findings)
		_, _ = fmt.Fprintln(stderr, "goproof-native:", stop.err)
		code, rep.Verdict, rep.Error = stop.code, stop.verdict, stop.err.Error()
		for _, r := range rep.Results {
			r.Reason = "not proved: " + stop.verdict
		}
	} else {
		code = prove(a, o, limit, rep, stdout)
	}
	wg.Wait()
	if buildErr != nil {
		rep.Build = &BuildResult{Output: "stage snapshot overlay: " + buildErr.Error()}
	}
	code = finish(o, rep, a, code, stderr)
	rep.Timing.TotalSeconds = time.Since(start).Seconds()
	if rep.Build != nil {
		if _, err := fmt.Fprintf(stdout, "  build ok=%v %.2fs (snapshot overlay)\n", rep.Build.OK, rep.Build.Seconds); err != nil {
			rep.Verdict, rep.Error, code = "error", err.Error(), 2
		}
		if !rep.Build.OK && rep.Build.Output != "" {
			_, _ = fmt.Fprintln(stderr, rep.Build.Output)
		}
	}
	rep.ExitCode = code
	if o.report != "" && (stop == nil || stop.verdict != "report-conflict") {
		if err := writeReport(o.report, rep); err != nil {
			_, _ = fmt.Fprintln(stderr, "goproof-native: report:", err)
			return 2
		}
	}
	return code
}

// prove runs every obligation with the shared budget and streams the
// historical native text output. It returns 0 only when every one proved.
func prove(a *analysis, o options, limit time.Duration, rep *Report, stdout io.Writer) int {
	if _, err := fmt.Fprintf(stdout, "goproof-native (experimental proof subset, not Gobra parity): %s %s/%s tags=%q\n", a.src.Name, o.target.GOOS, o.target.GOARCH, o.target.TagArg()); err != nil {
		rep.Verdict, rep.Error = "error", err.Error()
		return 2
	}
	ctx, cancel := context.WithTimeout(context.Background(), limit)
	defer cancel()
	proveStart := time.Now()
	defer func() { rep.Timing.ProveSeconds = time.Since(proveStart).Seconds() }()
	code := 0
	prover := nativegobra.NewProver(a.program.Functions)
	for i, obligation := range a.manifest.Obligations {
		began := time.Now()
		out := prover.Prove(ctx, obligation.Func)
		r := rep.Results[i]
		r.Status, r.Reason, r.Position, r.Seconds = out.Status, out.Reason, out.Position.String(), time.Since(began).Seconds()
		r.Callee, r.BlockedBy, r.AbstractModelKind = out.Callee, out.BlockedBy, out.AbstractModelKind
		if _, err := fmt.Fprintf(stdout, "  %s %s %s %s: %s\n", out.Status, obligation.ID, obligation.Func, out.Position, out.Reason); err != nil {
			rep.Verdict, rep.Error = "error", err.Error()
			return 2
		}
		for _, entry := range out.AbstractModel {
			r.AbstractModel = append(r.AbstractModel, Parameter{Name: entry.Name, Value: entry.Value})
			if _, err := fmt.Fprintf(stdout, "    abstract %s: %s = %s\n", out.AbstractModelKind, entry.Name, entry.Value); err != nil {
				rep.Verdict, rep.Error = "error", err.Error()
				return 2
			}
		}
		for _, param := range out.Parameters {
			r.Parameters = append(r.Parameters, Parameter{Name: param.Name, Value: param.Value})
			if _, err := fmt.Fprintf(stdout, "    %s = %s\n", param.Name, param.Value); err != nil {
				rep.Verdict, rep.Error = "error", err.Error()
				return 2
			}
		}
		if out.Status == "counterexample" && code == 0 {
			code = 1
		}
		if out.Status != "proved" && out.Status != "counterexample" {
			code = 2
		}
	}
	switch code {
	case 0:
		rep.Verdict = "proved"
	case 1:
		rep.Verdict = "counterexample"
	default:
		rep.Verdict = "not-proved"
	}
	return code
}

// finish re-checks the pinned inputs, applies the build gate and enforces the
// invariant that only a complete, unchanged, finding-free run is "proved".
func finish(o options, rep *Report, a *analysis, code int, stderr io.Writer) int {
	if a != nil && len(rep.Snapshot.Files) != 0 {
		if err := rep.Snapshot.verify(o.dir, o.target, a.src.Dir); err != nil {
			rep.Findings = append(rep.Findings, gateinput.Finding{Kind: "source-changed", Detail: err.Error()})
			_, _ = fmt.Fprintln(stderr, "goproof-native: source-changed:", err)
			rep.Verdict, code = "source-changed", 2
		} else {
			rep.Snapshot.UnchangedAfterRun = true
		}
	}
	proved := rep.Verdict == "proved" && len(rep.Findings) == 0 && len(rep.Results) != 0 && rep.Snapshot.UnchangedAfterRun
	for _, r := range rep.Results {
		proved = proved && r.Status == "proved"
	}
	if rep.Verdict == "proved" && !proved {
		rep.Verdict, code = "error", 2 // unreachable by construction; never let it read as proof
	}
	if rep.Verdict == "" {
		rep.Verdict, code = "error", 2
	}
	if rep.Build != nil && !rep.Build.OK && code == 0 {
		rep.Verdict, code = "build-failed", 1 // individual proof results are retained
	}
	return code
}
