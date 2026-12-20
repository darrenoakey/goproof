package main

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io/fs"
	"path"
)

// Update only after reviewing the source inventory, reference evidence, and
// adaptation expectations as one change. Deleting a row cannot shrink the gate.
const manifestSHA256 = "22de991389d7166b11e5414e4fe3872746c7a205dbee305bbf7d35183401a8d5"

type corpus struct {
	GobraTag    string    `json:"gobra_tag"`
	GobraCommit string    `json:"gobra_commit"`
	HistorySHA  string    `json:"history_sha256"`
	Cases       []fixture `json:"cases"`
}

type fixture struct {
	ID          string           `json:"id"`
	Category    string           `json:"category"`
	Path        string           `json:"path"`
	SHA         string           `json:"sha256"`
	Reference   *reference       `json:"reference,omitempty"`
	DerivedFrom string           `json:"derived_from,omitempty"`
	Differences string           `json:"differences,omitempty"`
	Expected    []functionResult `json:"expected_native,omitempty"`
	source      []byte
}

type reference struct {
	UpstreamPath string       `json:"upstream_path"`
	Flags        []string     `json:"flags,omitempty"`
	Evidence     string       `json:"evidence"`
	Verdict      string       `json:"verdict"`
	Diagnostics  []diagnostic `json:"diagnostics,omitempty"`
}

type diagnostic struct {
	Kind   string `json:"kind"`
	Line   int    `json:"line"`
	Column int    `json:"column,omitempty"`
}

func verifiedRead(root fs.FS, name, sha string) ([]byte, error) {
	b, err := fs.ReadFile(root, name)
	if err != nil {
		return nil, err
	}
	if fmt.Sprintf("%x", sha256.Sum256(b)) != sha {
		return nil, fmt.Errorf("%s: pin mismatch", name)
	}
	return b, nil
}

func loadCorpus(root fs.FS) (corpus, error) {
	var c corpus
	b, err := verifiedRead(root, "manifest.json", manifestSHA256)
	if err != nil {
		return c, err
	}
	if err := json.Unmarshal(b, &c); err != nil {
		return c, err
	}
	if _, err := verifiedRead(root, "historical-smoke.txt", c.HistorySHA); err != nil {
		return c, err
	}
	if err := c.validate(); err != nil {
		return c, err
	}
	inventory := make(map[string]bool)
	for i := range c.Cases {
		f := &c.Cases[i]
		inventory[f.Path] = true
		f.source, err = verifiedRead(root, f.Path, f.SHA)
		if err != nil {
			return c, err
		}
	}
	for _, dir := range []string{"native", "reference"} {
		entries, err := fs.ReadDir(root, dir)
		if err != nil {
			return c, err
		}
		for _, entry := range entries {
			name := path.Join(dir, entry.Name())
			if !inventory[name] {
				return c, fmt.Errorf("unlisted fixture: %s", name)
			}
		}
	}
	return c, nil
}

func (c corpus) validate() error {
	if len(c.Cases) == 0 || c.GobraTag == "" || c.GobraCommit == "" {
		return fmt.Errorf("incomplete corpus pin")
	}
	seen, files, originals := map[string]bool{}, map[string]bool{}, map[string]bool{}
	for _, f := range c.Cases {
		if f.ID == "" || f.Category == "" || seen[f.ID] || files[f.Path] || !fs.ValidPath(f.Path) {
			return fmt.Errorf("invalid or duplicate fixture %q (%s)", f.ID, f.Path)
		}
		seen[f.ID], files[f.Path] = true, true
		if r := f.Reference; r != nil {
			if path.Dir(f.Path) != "reference" || r.UpstreamPath == "" || r.Evidence == "" || r.Verdict == "" ||
				len(f.Expected) != 0 || f.DerivedFrom != "" || f.Differences != "" {
				return fmt.Errorf("incomplete reference definition: %s", f.ID)
			}
			originals[f.ID] = true
			continue
		}
		if path.Dir(f.Path) != "native" || f.DerivedFrom == "" || f.Differences == "" || len(f.Expected) == 0 {
			return fmt.Errorf("incomplete native adaptation: %s", f.ID)
		}
		functions := map[string]bool{}
		for _, e := range f.Expected {
			if e.Function == "" || functions[e.Function] || !e.Position.validFor(f.Path) ||
				(e.Verdict != proved && (e.Verdict != counterexample || e.Reason == "")) {
				return fmt.Errorf("invalid native expectation: %s/%s", f.ID, e.Function)
			}
			functions[e.Function] = true
		}
	}
	for _, f := range c.Cases {
		if f.Reference == nil && !originals[f.DerivedFrom] {
			return fmt.Errorf("missing original for %s: %s", f.ID, f.DerivedFrom)
		}
	}
	return nil
}
