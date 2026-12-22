package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The packages matrix replays the pinned multi-file rows of
// docs/parity-packages: a package of several files with its imports, exactly as
// upstream verifies it, through the package lane of the native verifier.

const packagesManifestSHA256 = "c91d42d802fddd820d68f7c86fca8a35b0b6865b2740e7901c89736e5b6e151d"

// packagesRow is one row of the pinned manifest.
type packagesRow struct {
	ID        string            `json:"id"`
	Dir       string            `json:"dir"`
	Roots     []string          `json:"roots"`
	Files     map[string]string `json:"files"`
	Reference *struct {
		Verdict     string `json:"verdict"`
		Diagnostics []struct {
			File string `json:"file"`
			Line int    `json:"line"`
			Kind string `json:"kind"`
		} `json:"diagnostics"`
	} `json:"reference"`
}

func loadPackagesCorpus(root fs.FS) ([]packagesRow, error) {
	b, err := verifiedRead(root, "manifest.json", packagesManifestSHA256)
	if err != nil {
		return nil, err
	}
	var m struct {
		GobraTag    string        `json:"gobra_tag"`
		GobraCommit string        `json:"gobra_commit"`
		Cases       []packagesRow `json:"cases"`
	}
	if err := json.Unmarshal(b, &m); err != nil {
		return nil, err
	}
	if m.GobraTag != "v26.09" || len(m.Cases) != 21 {
		return nil, fmt.Errorf("packages matrix: %d rows (%s), want 21 (v26.09)", len(m.Cases), m.GobraTag)
	}
	// every pinned file, by sha256, below the row's directory
	for i := range m.Cases {
		r := &m.Cases[i]
		if !fs.ValidPath(r.Dir) || len(r.Roots) == 0 || len(r.Files) == 0 {
			return nil, fmt.Errorf("packages matrix: invalid row %s", r.ID)
		}
		names := slices.Sorted(maps.Keys(r.Files))
		for _, n := range names {
			data, err := fs.ReadFile(root, path.Join(r.Dir, n))
			if err != nil {
				return nil, fmt.Errorf("packages matrix: %s: %w", r.ID, err)
			}
			if fmt.Sprintf("%x", sha256.Sum256(data)) != r.Files[n] {
				return nil, fmt.Errorf("packages matrix: %s: %s: pin mismatch", r.ID, n)
			}
		}
		for _, root := range r.Roots {
			if _, ok := r.Files[root]; !ok {
				return nil, fmt.Errorf("packages matrix: %s: root %s is not pinned", r.ID, root)
			}
		}
		_ = names
	}
	return m.Cases, nil
}

// replayPackages replays every row: the root files are the package, the row's
// directory is the include directory. Only the verified package decides.
func replayPackages(ctx context.Context, rows []packagesRow, root string) report {
	r := report{GobraTag: "v26.09", GobraCommit: "d2c5af5450540c502855e53f4a5af1ba7630c41f", Scope: "package lane: native frontend and solver on pinned multi-file rows; not wrapper parity", Counts: map[string]int{}}
	for _, row := range rows {
		caseCtx, cancel := context.WithTimeout(ctx, 5*time.Second)
		got := replayPackageRow(caseCtx, row, root)
		cancel()
		r.Counts[got.Status]++
		r.Cases = append(r.Cases, got)
	}
	r.Complete = len(rows) > 0 && r.Counts[matched] == len(rows)
	return r
}

func replayPackageRow(ctx context.Context, row packagesRow, root string) caseResult {
	base := filepath.Join(root, filepath.FromSlash(row.Dir))
	f := fixture{ID: row.ID, Category: "packages", Path: row.Dir}
	ref := &reference{UpstreamPath: row.Dir, Evidence: "upstream-annotations"}
	if row.Reference != nil {
		ref.Verdict, ref.Diagnostics = row.Reference.Verdict, nil
		for _, d := range row.Reference.Diagnostics {
			ref.Diagnostics = append(ref.Diagnostics, diagnostic{Kind: d.Kind, Line: d.Line, File: d.File})
		}
	}
	f.Reference = ref
	out := caseResult{fixture: f}
	finish := func(status, detail string) caseResult {
		if err := ctx.Err(); err != nil {
			status, detail = unknown, err.Error()
			if errors.Is(err, context.DeadlineExceeded) {
				status = timedOut
			}
		}
		out.Status, out.Detail = status, detail
		return out
	}
	var sources []front.PackageSource
	for _, n := range row.Roots {
		b, err := os.ReadFile(filepath.Join(base, n))
		if err != nil {
			return finish(unknown, err.Error())
		}
		sources = append(sources, front.PackageSource{Name: n, Src: b})
	}
	p, err := front.LoadGobraPackage(sources, front.PackageOptions{Include: []string{base}})
	var typed *front.RawTypeErrors
	if errors.As(err, &typed) {
		var want []string
		for _, d := range row.Reference.Diagnostics {
			want = append(want, d.File+":"+strconv.Itoa(d.Line)+" "+d.Kind)
		}
		for _, d := range typed.Diagnostics() {
			out.Diagnostics = append(out.Diagnostics, nativeDiagnostic{Kind: "type_error", Position: position{File: filepath.Base(d.Position.Filename), Line: d.Position.Line, Column: d.Position.Column}, Message: d.Message})
		}
		var got []string
		for _, d := range out.Diagnostics {
			got = append(got, d.Position.File+":"+strconv.Itoa(d.Position.Line)+" type_error")
		}
		slices.Sort(got)
		slices.Sort(want)
		if row.Reference.Verdict == "type-error" && slices.Equal(got, want) {
			return finish(matched, fmt.Sprintf("all %d pinned type-error sites matched", len(want)))
		}
		return finish(mismatch, fmt.Sprintf("type errors %v, want %v", got, want))
	}
	if err != nil {
		return finish(unsupported, err.Error())
	}
	prover, own, ownTotal := nativegobra.NewProver(p.Functions), 0, 0
	var got []string
	for _, fn := range p.Functions {
		isOwn := slices.Contains(p.Files, filepath.Base(fn.Position.Filename))
		if !isOwn {
			continue
		}
		ownTotal++
		res := prover.Prove(ctx, fn.Name)
		switch res.Status {
		case "proved":
			own++
		case "counterexample", "abstract-counterexample":
			got = append(got, filepath.Base(res.Position.Filename)+":"+strconv.Itoa(res.Position.Line)+" "+nativegobra.GobraError(res))
		}
	}
	want := []string{}
	for _, d := range row.Reference.Diagnostics {
		want = append(want, d.File+":"+strconv.Itoa(d.Line)+" "+d.Kind)
	}
	slices.Sort(got)
	slices.Sort(want)
	if own == ownTotal && len(want) == 0 {
		return finish(matched, "all functions of the verified package proved from the pinned sources")
	}
	if slices.Equal(got, want) {
		return finish(matched, fmt.Sprintf("all %d pinned sites matched; callers undecided as the oracle says", len(want)))
	}
	return finish(mismatch, fmt.Sprintf("got %v (%d/%d proved), want %v", got, own, ownTotal, want))
}
