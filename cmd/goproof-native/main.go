package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/gateinput"
	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

type options struct {
	dir, spec string
	target    gateinput.Target
}

func main() { os.Exit(run(os.Args[1:], os.Stdout, os.Stderr)) }

func run(args []string, stdout, stderr io.Writer) int {
	lock := len(args) > 0 && args[0] == "lock"
	if lock {
		args = args[1:]
	}
	fs := flag.NewFlagSet("goproof-native", flag.ContinueOnError)
	fs.SetOutput(stderr)
	fs.Usage = func() {
		_, _ = fmt.Fprintln(stderr, "usage: goproof-native [lock] [flags]\nExperimental finite scalar proof, with no JVM or native solver executable. Not Gobra parity.")
		fs.PrintDefaults()
	}
	var o options
	var tags string
	fs.StringVar(&o.dir, "dir", ".", "package directory")
	fs.StringVar(&o.spec, "spec", "", "locked spec manifest (default DIR/goproof.spec.json)")
	fs.StringVar(&o.target.GOOS, "goos", "", "GOOS (default: go env GOOS)")
	fs.StringVar(&o.target.GOARCH, "goarch", "", "GOARCH (default: go env GOARCH)")
	fs.StringVar(&tags, "tags", "", "comma-separated build tags")
	limit := fs.Duration("solve-timeout", 10*time.Second, "cumulative proof budget after loading the source, at most one minute")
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
	if tags != "" {
		o.target.Tags = strings.Split(tags, ",")
	}
	if err := o.selectHostTarget(); err != nil {
		_, _ = fmt.Fprintln(stderr, "goproof-native:", err)
		return 2
	}
	if o.spec == "" {
		o.spec = filepath.Join(o.dir, "goproof.spec.json")
	}
	return proveNative(o, *limit, lock, stdout, stderr)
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
		return fmt.Errorf("use the same Go version to build and run the verifier (built with %s)", runtime.Version())
	}
	if o.target.GOOS == "" {
		o.target.GOOS = actual[0]
	}
	if o.target.GOARCH == "" {
		o.target.GOARCH = actual[1]
	}
	if o.target.GOOS != runtime.GOOS || o.target.GOARCH != runtime.GOARCH {
		return fmt.Errorf("unsupported: native preview verifies only its runtime host target (%s/%s)", runtime.GOOS, runtime.GOARCH)
	}
	return nil
}

var idRE = regexp.MustCompile(`^[A-Za-z0-9_-]+$`)

func proveNative(o options, limit time.Duration, lock bool, stdout, stderr io.Writer) int {
	fail := func(code int, err error) int {
		_, _ = fmt.Fprintln(stderr, "goproof-native:", err)
		return code
	}
	src, err := gateinput.LoadSource(o.dir, o.target)
	if err != nil {
		return fail(2, err)
	}
	m, err := gateinput.LoadManifest(o.spec)
	if err != nil {
		return fail(2, err)
	}
	if findings := gateinput.Audit(src, m, o.spec, lock); len(findings) != 0 {
		for _, finding := range findings {
			_, _ = fmt.Fprintf(stderr, "%s %s %s: %s\n", finding.Kind, finding.ID, finding.Func, finding.Detail)
		}
		return fail(1, fmt.Errorf("locked specification audit failed"))
	}
	if src.ForeignFiles {
		return fail(2, fmt.Errorf("unsupported: selected foreign source or object files"))
	}
	if len(m.Obligations) == 0 || len(m.Assumptions) != 0 || len(src.PackageSpec) != 0 {
		return fail(2, fmt.Errorf("unsupported: requires obligations and permits no assumptions or package-level specifications"))
	}
	p, err := front.LoadFilesForArch(src.Files, o.target.GOARCH)
	if err != nil {
		return fail(2, err)
	}
	functions := make(map[string]front.Function, len(p.Functions))
	for _, f := range p.Functions {
		functions[f.Name] = f
	}
	for _, obligation := range m.Obligations {
		if !idRE.MatchString(obligation.ID) {
			return fail(1, fmt.Errorf("invalid obligation ID %q", obligation.ID))
		}
		if _, ok := functions[obligation.Func]; !ok {
			return fail(2, fmt.Errorf("obligation %s did not lower", obligation.ID))
		}
	}
	if lock {
		if _, err := gateinput.Lock(src, m, o.spec); err != nil {
			return fail(1, err)
		}
		if _, err := fmt.Fprintf(stdout, "locked %d obligation(s) in %s (not a proof)\n", len(m.Obligations), o.spec); err != nil {
			return fail(2, err)
		}
		return 0
	}
	if _, err := fmt.Fprintf(stdout, "goproof-native (experimental scalar subset, not Gobra parity): %s %s/%s tags=%q\n", src.Name, o.target.GOOS, o.target.GOARCH, o.target.TagArg()); err != nil {
		return fail(2, err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), limit)
	defer cancel()
	code := 0
	for _, obligation := range m.Obligations {
		out := nativegobra.Prove(ctx, functions[obligation.Func])
		if _, err := fmt.Fprintf(stdout, "  %s %s %s %s: %s\n", out.Status, obligation.ID, obligation.Func, out.Position, out.Reason); err != nil {
			return fail(2, err)
		}
		for _, param := range out.Parameters {
			if _, err := fmt.Fprintf(stdout, "    %s = %s\n", param.Name, param.Value); err != nil {
				return fail(2, err)
			}
		}
		if out.Status == "counterexample" && code == 0 {
			code = 1
		}
		if out.Status != "proved" && out.Status != "counterexample" {
			code = 2
		}
	}
	return code
}
