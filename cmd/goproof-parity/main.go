// Command goproof-parity replays the pinned functional fixture matrix using
// only the native frontend and verifier. It never starts a reference backend.
package main

import (
	"bytes"
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	iofs "io/fs"
	"os"
	"strings"
	"time"
)

func main() { os.Exit(run(context.Background(), os.Args[1:], os.Stdout, os.Stderr)) }

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	if len(args) > 0 && args[0] == "survey" {
		return runSurvey(ctx, args[1:], stdout, stderr)
	}
	fs := flag.NewFlagSet("goproof-parity", flag.ContinueOnError)
	fs.SetOutput(stderr)
	fs.Usage = func() {
		_, _ = fmt.Fprintln(stderr, "usage: goproof-parity [flags]\n       goproof-parity survey -help\nStrict native-only matrix: every pinned case must match for exit 0.")
		fs.PrintDefaults()
	}
	root := fs.String("fixtures", "docs/parity-fixtures", "directory containing the pinned manifest and sources for the selected matrix")
	expanded := fs.Bool("expanded", false, "select the separate pinned expanded upstream matrix")
	arrays := fs.Bool("arrays", false, "select the separate pinned array update/ownership matrix")
	permissions := fs.Bool("permissions", false, "select the separate pinned fractional permission and shared index matrix")
	loops := fs.Bool("loops", false, "select the separate pinned loop jump matrix")
	matchedFiles := fs.Bool("matched", false, "select the separate pinned matrix of other matched files")
	packages := fs.Bool("packages", false, "select the pinned matrix of multi-file packages and imports")
	jsonOutput := fs.Bool("json", false, "write the machine-readable matrix")
	budget := fs.Duration("timeout", 5*time.Second, "per-case native budget (positive, at most one minute)")
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() != 0 || *root == "" || *budget <= 0 || *budget > time.Minute {
		fs.Usage()
		return 2
	}
	load, selected := loadCorpus, 0
	rootSet := false
	fs.Visit(func(f *flag.Flag) { rootSet = rootSet || f.Name == "fixtures" })
	for _, m := range []struct {
		on   bool
		load func(iofs.FS) (corpus, error)
		root string
	}{
		{*expanded, loadExpandedCorpus, "docs/parity-expanded"},
		{*arrays, loadArraysCorpus, "docs/parity-arrays"},
		{*permissions, loadPermissionsCorpus, "docs/parity-permissions"},
		{*loops, loadLoopsCorpus, "docs/parity-loops"},
		{*matchedFiles, loadMatchedCorpus, "docs/parity-matched"},
	} {
		if !m.on {
			continue
		}
		selected++
		load = m.load
		if !rootSet {
			*root = m.root
		}
	}
	if selected > 1 {
		fs.Usage()
		return 2
	}
	if *packages {
		selected++
		if !rootSet {
			*root = "docs/parity-packages"
		}
	}
	if selected > 1 {
		fs.Usage()
		return 2
	}
	if *packages {
		rows, err := loadPackagesCorpus(os.DirFS(*root))
		if err != nil {
			_, _ = fmt.Fprintln(stderr, "goproof-parity: invalid corpus:", err)
			return 2
		}
		r := replayPackages(ctx, rows, *root)
		return write(stdout, stderr, r, *jsonOutput)
	}
	c, err := load(os.DirFS(*root))
	if err != nil {
		_, _ = fmt.Fprintln(stderr, "goproof-parity: invalid corpus:", err)
		return 2
	}
	r := replay(ctx, c, *budget)
	return write(stdout, stderr, r, *jsonOutput)
}

func write(stdout, stderr io.Writer, r report, jsonOutput bool) int {
	var err error
	if jsonOutput {
		e := json.NewEncoder(stdout)
		e.SetIndent("", "  ")
		err = e.Encode(r)
	} else {
		err = writeText(stdout, r)
	}
	if err != nil {
		_, _ = fmt.Fprintln(stderr, "goproof-parity: write report:", err)
		return 2
	}
	if !r.Complete {
		return 1
	}
	return 0
}

func writeText(w io.Writer, r report) error {
	var b bytes.Buffer
	fmt.Fprintf(&b, "Gobra %s @ %s; %s\n", r.GobraTag, r.GobraCommit, r.Scope)
	for _, row := range r.Cases {
		fmt.Fprintf(&b, "%s [%s] %s: %s\n", row.ID, row.Category, row.Status, row.Detail)
		if ref := row.Reference; ref != nil {
			fmt.Fprintf(&b, "  reference: %s (%s) %s", ref.Verdict, ref.Evidence, ref.UpstreamPath)
			if len(ref.Flags) > 0 {
				fmt.Fprintf(&b, " [%s]", strings.Join(ref.Flags, " "))
			}
			fmt.Fprintln(&b)
			for _, d := range ref.Diagnostics {
				fmt.Fprintf(&b, "    %s at %d", d.Kind, d.Line)
				if d.Column > 0 {
					fmt.Fprintf(&b, ":%d", d.Column)
				}
				fmt.Fprintln(&b)
			}
		} else {
			fmt.Fprintf(&b, "  adaptation of %s: %s\n", row.DerivedFrom, row.Differences)
			writeResults(&b, "expected", row.Expected)
		}
		writeResults(&b, "observed", row.Observed)
		for _, d := range row.Diagnostics {
			fmt.Fprintf(&b, "  observed %s at %s:%d:%d: %s\n", d.Kind, d.Position.File, d.Position.Line, d.Position.Column, d.Message)
		}
	}
	fmt.Fprintf(&b, "matched %d/%d; complete=%t", r.Counts[matched], len(r.Cases), r.Complete)
	for _, status := range []string{mismatch, unknown, unsupported, timedOut, unported} {
		fmt.Fprintf(&b, "; %s=%d", status, r.Counts[status])
	}
	fmt.Fprintln(&b)
	_, err := b.WriteTo(w)
	return err
}

func writeResults(b *bytes.Buffer, label string, results []functionResult) {
	for _, f := range results {
		p := f.Position
		fmt.Fprintf(b, "  %s %s: %s at %s:%d:%d", label, f.Function, f.Verdict, p.File, p.Line, p.Column)
		if f.Reason != "" {
			fmt.Fprintf(b, " (%s)", f.Reason)
		}
		fmt.Fprintln(b)
	}
}
