package main

import (
	"context"
	"embed"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"runtime/debug"
	"strings"
	"time"
)

// version is stamped by release builds (-ldflags "-X main.version=vX.Y.Z");
// `go install module@version` builds report the module version instead.
var version = ""

func goproofVersion() string {
	if version != "" {
		return version
	}
	if bi, ok := debug.ReadBuildInfo(); ok && bi.Main.Version != "" && bi.Main.Version != "(devel)" {
		return bi.Main.Version
	}
	return "devel"
}

func printVersion(w io.Writer) {
	fmt.Fprintf(w, "goproof %s\n", goproofVersion())
	fmt.Fprintf(w, "toolchain %s\n", pinSetID())
	fmt.Fprintf(w, "  Gobra %s  ghcr.io/%s@%s (source revision %s)\n", gobraPin.Version, gobraPin.Repository, gobraPin.ManifestDigest, gobraPin.Revision)
	fmt.Fprintf(w, "  Eclipse Temurin JRE %s\n", jreVersion)
	fmt.Fprintf(w, "  Z3 %s\n", z3Version)
	fmt.Fprintf(w, "platform %s", currentPlatform())
	if p, ok := platformPins[currentPlatform()]; !ok {
		fmt.Fprintln(w, " (not supported)")
	} else if p.Verified {
		fmt.Fprintln(w, " (supported)")
	} else {
		fmt.Fprintln(w, " (pinned, not verified for this release)")
	}
}

func resolveHome(flagValue string) (string, error) {
	if flagValue != "" {
		return filepath.Abs(flagValue)
	}
	return defaultHome()
}

func runToolchainCommand(cmd string, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("goproof "+cmd, flag.ContinueOnError)
	fs.SetOutput(stderr)
	homeFlag := fs.String("home", "", "toolchain home (default: the user cache directory + /goproof)")
	keep := fs.Bool("keep", false, "doctor: keep the staged sample packages and print where")
	noCheck := fs.Bool("no-check", false, "setup: install and verify digests only, skip the doctor self-check")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	home, err := resolveHome(*homeFlag)
	if err != nil {
		fmt.Fprintln(stderr, "goproof:", err)
		return 2
	}
	switch cmd {
	case "setup":
		if _, err := Setup(context.Background(), home, stdout); err != nil {
			fmt.Fprintln(stderr, "goproof setup:", err)
			return 1
		}
		if *noCheck {
			return 0
		}
		fmt.Fprintln(stdout)
		return doctor(home, false, stdout, stderr)
	case "uninstall":
		if err := Uninstall(home, stdout); err != nil {
			fmt.Fprintln(stderr, "goproof uninstall:", err)
			return 1
		}
		return 0
	}
	return doctor(home, *keep, stdout, stderr)
}

//go:embed selftest
var selftest embed.FS

// doctor is the one-command installed verifier: the toolchain must verify,
// the fixed sample must prove, and the broken sample must be rejected with an
// overflow message. Anything else fails.
func doctor(home string, keep bool, stdout, stderr io.Writer) int {
	start := time.Now()
	fmt.Fprintf(stdout, "goproof doctor (%s, %s)\n", goproofVersion(), currentPlatform())
	inst, err := verifyInstalled(home)
	if err != nil {
		fmt.Fprintln(stderr, "FAIL toolchain:", err)
		return 1
	}
	fmt.Fprintf(stdout, "ok   toolchain %s verified (gobra.jar sha256 %s…)\n", inst.PinSet, inst.JarSHA256[:12])
	dir, err := os.MkdirTemp("", "goproof-doctor-")
	if err != nil {
		fmt.Fprintln(stderr, "FAIL:", err)
		return 1
	}
	if keep {
		fmt.Fprintf(stdout, "     samples kept in %s\n", dir)
	} else {
		defer os.RemoveAll(dir)
	}
	if err := fs.WalkDir(selftest, "selftest", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		data, err := selftest.ReadFile(p)
		if err != nil {
			return err
		}
		rel := strings.TrimSuffix(strings.TrimPrefix(p, "selftest/"), ".txt") // *.txt keeps the samples out of this module
		target := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			return err
		}
		return os.WriteFile(target, data, 0o644)
	}); err != nil {
		fmt.Fprintln(stderr, "FAIL staging samples:", err)
		return 1
	}
	ok := true
	for _, c := range []struct {
		pkg     string
		verdict string
	}{{"fixed", "proved"}, {"broken", "not-proved"}} {
		pkg := filepath.Join(dir, c.pkg)
		var out strings.Builder
		if code := run([]string{"lock", "-dir", pkg}, &out, &out); code != 0 {
			fmt.Fprintf(stderr, "FAIL lock %s: %s", c.pkg, out.String())
			return 1
		}
		rep := filepath.Join(dir, c.pkg+".report.json")
		out.Reset()
		run([]string{"check", "-dir", pkg, "-home", home, "-mode", "report", "-report", rep}, &out, &out)
		r, err := readReport(rep)
		switch {
		case err != nil:
			fmt.Fprintf(stderr, "FAIL %s sample: no report: %v\n%s", c.pkg, err, out.String())
			ok = false
		case r.Verdict != c.verdict:
			fmt.Fprintf(stderr, "FAIL %s sample: verdict %s, want %s\n%s", c.pkg, r.Verdict, c.verdict, out.String())
			ok = false
		case c.verdict == "not-proved" && !strings.Contains(strings.Join(r.Results[0].Messages, " "), "overflow"):
			fmt.Fprintf(stderr, "FAIL broken sample rejected for the wrong reason:\n%s", out.String())
			ok = false
		default:
			fmt.Fprintf(stdout, "ok   %-6s sample: %s as expected (%.1fs)\n", c.pkg, r.Verdict, r.Timing.TotalSeconds)
			for _, m := range r.Results[0].Messages {
				fmt.Fprintf(stdout, "       %s\n", m)
			}
		}
	}
	if !ok {
		return 1
	}
	fmt.Fprintf(stdout, "doctor: all checks passed in %.1fs\n", time.Since(start).Seconds())
	return 0
}
