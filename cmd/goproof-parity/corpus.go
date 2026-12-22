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
const manifestSHA256 = "6bdcef4cd245bf02e2c4ac346828bfc8f2f633649d8643da355a3990d8bfb345"

const expandedManifestSHA256 = "c9974cc4efe717929c16c6317ad7045d7d41065e0c846aa8009043c4bb1d5000"

const arraysManifestSHA256 = "d2aa276bbd9d76a0dea20c84ecf32a89043fb1d169f03d29bfbbc247c2cd8442"

const permissionsManifestSHA256 = "55d1b45ad62dee299f9da4c00906ee15df24560723b4b1518144b3a99361dd2b"

const loopsManifestSHA256 = "e3205c240f2bf3254d51aee238aae9b3b73dd063a6591dae6602d75ee0346f4d"

const matchedManifestSHA256 = "ecff878eff1ffa719112be366c211adf4448ad18524bbd605ba6ce59cf08186c"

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
	File   string `json:"file,omitempty"` // set by the packages matrix: a row has several files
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
	return loadPinnedCorpus(root, manifestSHA256, true)
}

func loadExpandedCorpus(root fs.FS) (corpus, error) {
	return loadPinnedCorpus(root, expandedManifestSHA256, false)
}

func loadArraysCorpus(root fs.FS) (corpus, error) {
	return loadPinnedCorpus(root, arraysManifestSHA256, false)
}

func loadPermissionsCorpus(root fs.FS) (corpus, error) {
	return loadPinnedCorpus(root, permissionsManifestSHA256, false)
}

func loadLoopsCorpus(root fs.FS) (corpus, error) {
	return loadPinnedCorpus(root, loopsManifestSHA256, false)
}

func loadMatchedCorpus(root fs.FS) (corpus, error) {
	return loadPinnedCorpus(root, matchedManifestSHA256, false)
}

func loadPinnedCorpus(root fs.FS, pin string, historical bool) (corpus, error) {
	var c corpus
	b, err := verifiedRead(root, "manifest.json", pin)
	if err != nil {
		return c, err
	}
	if err := json.Unmarshal(b, &c); err != nil {
		return c, err
	}
	dirs := []string{"reference"}
	if historical {
		if _, err := verifiedRead(root, "historical-smoke.txt", c.HistorySHA); err != nil {
			return c, err
		}
		dirs = append(dirs, "native")
	} else if c.HistorySHA != "" {
		return c, fmt.Errorf("unexpected historical evidence in expanded manifest")
	}
	if err := c.validate(); err != nil {
		return c, err
	}
	inventory := make(map[string]bool)
	for i := range c.Cases {
		f := &c.Cases[i]
		if !historical && f.Reference == nil {
			return c, fmt.Errorf("expanded matrix requires unmodified reference fixtures: %s", f.ID)
		}
		inventory[f.Path] = true
		f.source, err = verifiedRead(root, f.Path, f.SHA)
		if err != nil {
			return c, err
		}
	}
	for _, dir := range dirs {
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
