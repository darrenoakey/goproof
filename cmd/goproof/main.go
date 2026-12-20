// Command goproof proves selected properties of existing Go code with Gobra.
//
// Contracts are written as `// @` comments on ordinary Go functions, listed in a
// locked goproof.spec.json, and proved by the pinned Gobra/Viper/Z3 toolchain
// that `goproof setup` installs, against exactly the files `go build` selects.
//
//	goproof setup              install and verify the pinned Gobra + Java + Z3 toolchain
//	goproof doctor             one-command check: a correct sample proves, a wrong one is rejected
//	goproof lock  -dir PKG     pin the contracts in PKG/goproof.spec.json
//	goproof check -dir PKG     prove PKG's obligations
//	goproof gate  -dir PKG     go build and prove concurrently
//	goproof version            goproof and toolchain versions
//	goproof uninstall          remove the toolchain home goproof created
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"time"
)

// Boundaries are reported verbatim with every result: a "proved" verdict
// means exactly this much and no more.
var Boundaries = []string{
	"Gobra/Viper/Z3 and the JVM are trusted; Gobra's Go frontend semantics are not mechanically tied to the gc compiler.",
	"Only functions listed as obligations are proved; listed assumptions are trusted contracts, reported below.",
	"Each obligation is proved modularly against the contracts (not bodies) of the other listed functions.",
	"Only build-selected files for the stated GOOS/GOARCH/tags are covered; other configurations are separate targets.",
	"Gobra v26.09 does not overflow-check defined integer types (e.g. time.Duration); goproof rewrites each such operation in the staged copy to its underlying basic type, which Gobra checks, and refuses shapes it cannot rewrite faithfully. With -overflow=false no integer overflow is checked at all.",
	"Termination is proved only where a contract carries `decreases`; concurrency, cgo, unsafe, reflection, generics and cross-package callees are outside goproof's scope.",
	"not-proved, timeout, deferred and error mean the proof was not established; none of them is by itself evidence of a bug.",
}

type Report struct {
	Tool        string       `json:"tool"`
	Dir         string       `json:"dir"`
	Package     string       `json:"package"`
	Target      Target       `json:"target"`
	Toolchain   string       `json:"toolchain,omitempty"`
	Precision   string       `json:"precision"`
	Mode        string       `json:"mode"`
	Findings    []Finding    `json:"findings"`
	Results     []*Result    `json:"results"`
	Assumptions []Assumption `json:"assumptions"`
	Boundaries  []string     `json:"soundness_boundaries"`
	Timing      Timing       `json:"timing"`
	Build       *BuildResult `json:"build,omitempty"`
	Verdict     string       `json:"verdict"`
}

type Timing struct {
	AuditSeconds float64 `json:"audit_seconds"`
	ProveSeconds float64 `json:"prove_seconds"`
	TotalSeconds float64 `json:"total_seconds"`
	CacheHits    int     `json:"cache_hits"`
	CacheMisses  int     `json:"cache_misses"`
}

type BuildResult struct {
	OK      bool    `json:"ok"`
	Seconds float64 `json:"seconds"`
	Output  string  `json:"output,omitempty"`
}

type options struct {
	dir, spec, toolchain, home, cache, work, report, precision, mode string
	target                                                           Target
	cfg                                                              ProverConfig
}

var idRE = regexp.MustCompile(`^[A-Za-z0-9_-]+$`)

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

const usage = `usage: goproof <command> [flags]

commands:
  setup      install the pinned Gobra + Java + Z3 toolchain, then run doctor
  doctor     prove a built-in correct sample and reject a built-in wrong one
  lock       pin the contracts of -dir PKG in its goproof.spec.json
  check      prove the obligations of -dir PKG
  gate       go build -dir PKG and prove it concurrently
  version    print goproof and toolchain versions
  uninstall  remove the toolchain home that setup created

run "goproof <command> -h" for the flags of one command.
`

func run(args []string, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		fmt.Fprint(stderr, usage)
		return 2
	}
	cmd, rest := args[0], args[1:]
	switch cmd {
	case "help", "-h", "-help", "--help":
		fmt.Fprint(stdout, usage)
		return 0
	case "version", "-version", "--version":
		printVersion(stdout)
		return 0
	case "setup", "doctor", "uninstall":
		return runToolchainCommand(cmd, rest, stdout, stderr)
	case "lock", "check", "gate":
	default:
		fmt.Fprintf(stderr, "goproof: unknown command %q\n\n%s", cmd, usage)
		return 2
	}
	fs := flag.NewFlagSet("goproof "+cmd, flag.ContinueOnError)
	fs.SetOutput(stderr)
	var o options
	var tags string
	fs.StringVar(&o.dir, "dir", ".", "package directory")
	fs.StringVar(&o.spec, "spec", "", "spec manifest (default DIR/goproof.spec.json)")
	fs.StringVar(&o.toolchain, "toolchain", "", "advanced: toolchain JSON {java,gobra,z3} instead of the one `goproof setup` installed")
	fs.StringVar(&o.home, "home", "", "toolchain home (default: the user cache directory + /goproof)")
	fs.StringVar(&o.cache, "cache", "", "proof cache directory (empty disables caching)")
	fs.StringVar(&o.work, "work", "", "scratch directory for staged packages (default: fresh temp dir)")
	fs.StringVar(&o.report, "report", "", "write the JSON report here")
	fs.StringVar(&o.precision, "precision", "changed", "audit (no prover) | changed (prove cache misses) | full (ignore cache)")
	fs.StringVar(&o.mode, "mode", "enforce", "enforce (non-proof fails) | report (proof never fails the command)")
	fs.StringVar(&o.target.GOOS, "goos", "", "GOOS (default: go env GOOS)")
	fs.StringVar(&o.target.GOARCH, "goarch", "", "GOARCH (default: go env GOARCH)")
	fs.StringVar(&tags, "tags", "", "comma-separated build tags")
	fs.BoolVar(&o.cfg.Overflow, "overflow", true, "prove absence of integer overflow")
	fs.DurationVar(&o.cfg.PackageTimeout, "package-timeout", 120*time.Second, "per-obligation prover timeout")
	fs.DurationVar(&o.cfg.Deadline, "deadline", 240*time.Second, "hard wall-clock cap per prover JVM (process group killed)")
	fs.IntVar(&o.cfg.HeapMB, "heap-mb", 2048, "JVM heap cap")
	fs.IntVar(&o.cfg.Nice, "nice", 10, "scheduling niceness for the prover")
	fs.IntVar(&o.cfg.Jobs, "jobs", 1, "max concurrent prover JVMs")
	fs.Float64Var(&o.cfg.MaxLoadPerCPU, "max-load-per-cpu", 0, "defer proving when 1-min load per CPU exceeds this (0 = off)")
	if err := fs.Parse(rest); err != nil {
		return 2
	}
	if tags != "" {
		o.target.Tags = strings.Split(tags, ",")
	}
	if err := o.resolveTarget(); err != nil {
		fmt.Fprintln(stderr, "goproof:", err)
		return 2
	}
	if o.spec == "" {
		o.spec = filepath.Join(o.dir, "goproof.spec.json")
	}
	if cmd == "lock" {
		return doLock(o, stdout, stderr)
	}
	return doCheck(o, cmd == "gate", stdout, stderr)
}

func (o *options) resolveTarget() error {
	for _, v := range []struct {
		dst  *string
		name string
	}{{&o.target.GOOS, "GOOS"}, {&o.target.GOARCH, "GOARCH"}} {
		if *v.dst != "" {
			continue
		}
		out, err := exec.Command("go", "env", v.name).Output()
		if err != nil {
			return fmt.Errorf("go env %s: %v", v.name, err)
		}
		*v.dst = strings.TrimSpace(string(out))
	}
	switch o.target.GOARCH {
	case "amd64", "arm64", "ppc64", "ppc64le", "mips64", "mips64le", "riscv64", "s390x", "loong64":
	default:
		return fmt.Errorf("unsupported GOARCH %q: goproof proves 64-bit int targets only", o.target.GOARCH)
	}
	switch o.precision {
	case "audit", "changed", "full":
	default:
		return fmt.Errorf("-precision must be audit, changed or full")
	}
	if o.mode != "enforce" && o.mode != "report" {
		return fmt.Errorf("-mode must be enforce or report")
	}
	return nil
}

func doLock(o options, stdout, stderr io.Writer) int {
	src, err := LoadSource(o.dir, o.target)
	if err != nil {
		fmt.Fprintln(stderr, "goproof:", err)
		return 2
	}
	m, err := LoadManifest(o.spec)
	if err != nil {
		fmt.Fprintln(stderr, "goproof:", err)
		return 2
	}
	findings, err := Lock(src, m, o.spec)
	for _, f := range findings {
		fmt.Fprintf(stderr, "%s %s %s: %s\n", f.Kind, f.ID, f.Func, f.Detail)
	}
	if err != nil {
		fmt.Fprintln(stderr, "goproof:", err)
		return 1
	}
	fmt.Fprintf(stdout, "locked %d obligation(s), %d assumption(s) in %s\n", len(m.Obligations), len(m.Assumptions), o.spec)
	return 0
}

func goBuild(dir string, t Target) *BuildResult {
	start := time.Now()
	cmd := exec.Command("go", "build", "-tags", t.TagArg(), "-o", os.DevNull, ".")
	cmd.Dir, cmd.Env = dir, t.Env()
	out, err := cmd.CombinedOutput()
	return &BuildResult{OK: err == nil, Seconds: time.Since(start).Seconds(), Output: strings.TrimSpace(string(out))}
}

func doCheck(o options, gate bool, stdout, stderr io.Writer) int {
	start := time.Now()
	var wg sync.WaitGroup
	var build *BuildResult
	if gate {
		wg.Add(1)
		go func() { defer wg.Done(); build = goBuild(o.dir, o.target) }()
	}
	rep, err := prove(o, start)
	wg.Wait()
	if err != nil {
		fmt.Fprintln(stderr, "goproof:", err)
		return 2
	}
	rep.Build = build
	rep.Timing.TotalSeconds = time.Since(start).Seconds()
	printSummary(stdout, rep)
	if o.report != "" {
		data, _ := json.MarshalIndent(rep, "", "  ")
		if err := os.WriteFile(o.report, append(data, '\n'), 0o644); err != nil {
			fmt.Fprintln(stderr, "goproof:", err)
			return 2
		}
	}
	if build != nil && !build.OK {
		return 1 // the existing build gate is never softened by proof mode
	}
	if o.mode == "enforce" && rep.Verdict != "proved" {
		return 1
	}
	return 0
}

func prove(o options, start time.Time) (*Report, error) {
	src, err := LoadSource(o.dir, o.target)
	if err != nil {
		return nil, err
	}
	m, err := LoadManifest(o.spec)
	if err != nil {
		return nil, err
	}
	rep := &Report{Tool: cacheSchema, Dir: src.Dir, Package: src.Name, Target: o.target, Precision: o.precision,
		Mode: o.mode, Assumptions: m.Assumptions, Boundaries: Boundaries, Findings: Audit(src, m, o.spec, false)}
	for _, ob := range m.Obligations {
		if !idRE.MatchString(ob.ID) {
			rep.Findings = append(rep.Findings, Finding{Kind: "bad-id", ID: ob.ID, Detail: "obligation IDs must match " + idRE.String()})
		}
	}
	rep.Timing.AuditSeconds = time.Since(start).Seconds()
	blocked := map[string]string{}
	for _, f := range rep.Findings {
		if f.ID != "" {
			blocked[f.ID] = f.Kind
		}
	}
	var tc *Toolchain
	var typed *Typed
	if o.precision != "audit" && len(rep.Findings) == 0 {
		if o.toolchain == "" {
			home, err := resolveHome(o.home)
			if err != nil {
				return nil, err
			}
			if _, err := verifyInstalled(home); err != nil {
				return nil, err
			}
			o.toolchain = managedToolchainFile(home)
		}
		if tc, err = LoadToolchain(o.toolchain); err != nil {
			return nil, err
		}
		rep.Toolchain = tc.Desc
		if o.cfg.Overflow {
			if typed, err = TypeCheck(src, o.target); err != nil {
				return nil, fmt.Errorf("named-int guard needs a typed package: %v", err)
			}
		}
	}
	var misses []job
	for _, ob := range m.Obligations {
		r := &Result{ID: ob.ID, Func: ob.Func, Cache: "off"}
		rep.Results = append(rep.Results, r)
		switch {
		case blocked[ob.ID] != "":
			r.Status, r.Reason = "error", "audit: "+blocked[ob.ID]
			continue
		case len(rep.Findings) > 0:
			r.Status, r.Reason = "error", "audit findings block proving"
			continue
		case o.precision == "audit":
			r.Status, r.Reason = "not-proved", "precision=audit: contracts checked, prover not run"
			continue
		}
		staged, guards, err := StageObligation(src, m, ob.Func, typed)
		r.NamedIntGuards = guards
		if err != nil {
			r.Status, r.Reason = "error", err.Error()
			continue
		}
		r.Key = ObligationKey(tc, o.cfg, o.target, src, ob.ID, staged)
		if o.cache != "" {
			r.Cache = "miss"
			if o.precision == "changed" && cacheGet(o.cache, r.Key) {
				r.Cache, r.Status = "hit", "proved"
				rep.Timing.CacheHits++
				continue
			}
		}
		rep.Timing.CacheMisses++
		misses = append(misses, job{res: r, staged: staged})
	}
	if len(misses) > 0 {
		work := o.work
		if work == "" {
			if work, err = os.MkdirTemp("", "goproof-"); err != nil {
				return nil, err
			}
			defer os.RemoveAll(work)
		}
		ps := time.Now()
		if err := ProveAll(context.Background(), tc, o.cfg, work, o.cache, misses); err != nil {
			return nil, err
		}
		rep.Timing.ProveSeconds = time.Since(ps).Seconds()
	}
	sort.Slice(rep.Results, func(i, j int) bool { return rep.Results[i].ID < rep.Results[j].ID })
	rep.Verdict = "proved"
	if len(rep.Findings) > 0 {
		rep.Verdict = "audit-failed"
	} else {
		for _, r := range rep.Results {
			if r.Status != "proved" {
				rep.Verdict = "not-proved"
			}
		}
	}
	if len(m.Obligations) == 0 && rep.Verdict == "proved" {
		rep.Verdict = "audit-failed"
		rep.Findings = append(rep.Findings, Finding{Kind: "no-obligations", Detail: "manifest lists no obligations; nothing would be proved"})
	}
	return rep, nil
}

func printSummary(w io.Writer, r *Report) {
	fmt.Fprintf(w, "goproof %s %s/%s tags=%q precision=%s mode=%s\n", r.Package, r.Target.GOOS, r.Target.GOARCH, strings.Join(r.Target.Tags, ","), r.Precision, r.Mode)
	for _, f := range r.Findings {
		fmt.Fprintf(w, "  FINDING %s %s %s: %s\n", f.Kind, f.ID, f.Func, f.Detail)
	}
	for _, x := range r.Results {
		fmt.Fprintf(w, "  %-10s %-14s %-12s cache=%-4s %6.1fs %s\n", x.Status, x.ID, x.Func, x.Cache, x.Seconds, x.Reason)
		for _, m := range x.Messages {
			fmt.Fprintf(w, "      %s\n", m)
		}
	}
	for _, a := range r.Assumptions {
		fmt.Fprintf(w, "  ASSUMED    %s: %s\n", a.Func, a.Reason)
	}
	if r.Build != nil {
		fmt.Fprintf(w, "  build ok=%v %.2fs\n", r.Build.OK, r.Build.Seconds)
	}
	fmt.Fprintf(w, "  verdict=%s audit=%.2fs prove=%.1fs total=%.1fs hits=%d misses=%d\n", r.Verdict,
		r.Timing.AuditSeconds, r.Timing.ProveSeconds, r.Timing.TotalSeconds, r.Timing.CacheHits, r.Timing.CacheMisses)
}

func readReport(path string) (*Report, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var r Report
	if err := json.Unmarshal(data, &r); err != nil {
		return nil, err
	}
	if len(r.Results) == 0 {
		return nil, fmt.Errorf("report %s has no results", path)
	}
	return &r, nil
}
