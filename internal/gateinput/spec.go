package gateinput

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
)

// Manifest is the locked specification for one package. Contracts are pinned
// by hash, so an implementation can change freely while any edit to a
// contract, the package-level spec, or the requirements text it was derived
// from fails until a reviewer re-locks it.
type Manifest struct {
	Package            string       `json:"package"`
	Requirements       string       `json:"requirements"`
	RequirementsSHA256 string       `json:"requirements_sha256"`
	PackageSpecSHA256  string       `json:"package_spec_sha256"`
	Obligations        []Obligation `json:"obligations"`
	Assumptions        []Assumption `json:"assumptions"`
}

type Obligation struct {
	ID             string `json:"id"`
	Func           string `json:"func"`
	Requirement    string `json:"requirement"`
	ContractSHA256 string `json:"contract_sha256"`
}

// Assumption is a function whose contract is trusted, not proved. Every one
// is reported, so the soundness boundary is always visible.
type Assumption struct {
	Func           string `json:"func"`
	Reason         string `json:"reason"`
	ContractSHA256 string `json:"contract_sha256"`
}

type Finding struct {
	Kind   string `json:"kind"`
	ID     string `json:"id,omitempty"`
	Func   string `json:"func,omitempty"`
	Detail string `json:"detail"`
}

func LoadManifest(path string) (*Manifest, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseManifest(path, data)
}

// ParseManifest decodes the precise bytes already pinned by an input snapshot.
func ParseManifest(path string, data []byte) (*Manifest, error) {
	var m Manifest
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, fmt.Errorf("%s: %v", path, err)
	}
	if m.Requirements == "" {
		return nil, fmt.Errorf("%s: requirements path is required (specs are derived from requirements, not code)", path)
	}
	return &m, nil
}

func (m *Manifest) Save(path string) error {
	data, err := json.MarshalIndent(m, "", "  ")
	if err != nil {
		return err
	}
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, append(data, '\n'), 0o644); err != nil {
		return err
	}
	return os.Rename(tmp, path)
}

func (m *Manifest) ObligationFor(key string) *Obligation {
	for i := range m.Obligations {
		if m.Obligations[i].Func == key {
			return &m.Obligations[i]
		}
	}
	return nil
}

func (m *Manifest) AssumptionFor(key string) *Assumption {
	for i := range m.Assumptions {
		if m.Assumptions[i].Func == key {
			return &m.Assumptions[i]
		}
	}
	return nil
}

// Audit checks the manifest against the build-selected source before any
// prover runs. Every finding is fail-closed: an obligation that cannot be
// located or whose contract moved is never reported as proved.
func Audit(src *Source, m *Manifest, manifestPath string, locking bool) []Finding {
	reqSHA, err := FileSHA(filepath.Join(filepath.Dir(manifestPath), m.Requirements))
	return AuditPinned(src, m, reqSHA, err, locking)
}

// AuditPinned checks a source and decoded manifest against exactly the
// requirements digest (or read error) recorded in the input snapshot.
func AuditPinned(src *Source, m *Manifest, reqSHA string, reqErr error, locking bool) []Finding {
	var out []Finding
	add := func(kind, id, fn, format string, a ...any) {
		out = append(out, Finding{Kind: kind, ID: id, Func: fn, Detail: fmt.Sprintf(format, a...)})
	}
	if m.Package != src.Name {
		add("package-mismatch", "", "", "manifest names package %q, build selected %q", m.Package, src.Name)
	}
	switch {
	case reqErr != nil:
		add("requirements-missing", "", "", "%v", reqErr)
	case !locking && reqSHA != m.RequirementsSHA256:
		add("requirements-drift", "", "", "requirements text changed since the spec was locked")
	}
	if !locking && hashLines(src.PackageSpec) != m.PackageSpecSHA256 {
		add("package-spec-drift", "", "", "package-level spec lines changed since lock")
	}
	ids := map[string]bool{}
	for _, o := range m.Obligations {
		if ids[o.ID] {
			add("duplicate-obligation", o.ID, o.Func, "obligation ID listed twice")
		}
		ids[o.ID] = true
		fi := src.Funcs[o.Func]
		switch {
		case fi == nil:
			add("missing-obligation", o.ID, o.Func, "function not present in the build-selected files")
		case fi.Marker == "":
			add("missing-obligation", o.ID, o.Func, "function has no `goproof:obligation %s` marker", o.ID)
		case fi.Marker != o.ID:
			add("missing-obligation", o.ID, o.Func, "function carries marker %q, want goproof:obligation %s", fi.Marker, o.ID)
		case len(fi.Contract) == 0:
			add("missing-obligation", o.ID, o.Func, "function has no // @ contract")
		case !fi.HasBody:
			add("missing-obligation", o.ID, o.Func, "function has no body to prove")
		case !locking && hashLines(fi.Contract) != o.ContractSHA256:
			add("spec-drift", o.ID, o.Func, "contract differs from the locked spec")
		}
	}
	for _, a := range m.Assumptions {
		fi := src.Funcs[a.Func]
		switch {
		case fi == nil:
			add("missing-assumption", "", a.Func, "assumed function not present in the build-selected files")
		case m.ObligationFor(a.Func) != nil:
			add("assumption-conflict", "", a.Func, "function is both an obligation and an assumption")
		case !locking && hashLines(fi.Contract) != a.ContractSHA256:
			add("spec-drift", "", a.Func, "assumed contract differs from the locked spec")
		}
	}
	keys := make([]string, 0, len(src.Funcs))
	for k := range src.Funcs {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fi := src.Funcs[k]
		if fi.Marker != "" && !ids[fi.Marker] {
			add("unregistered-obligation", fi.Marker, k, "marker has no manifest entry")
		}
		if len(fi.Contract) > 0 && m.ObligationFor(k) == nil && m.AssumptionFor(k) == nil {
			add("unregistered-contract", "", k, "contract is neither proved nor declared as an assumption")
		}
	}
	return out
}

// Lock pins the current contracts. It refuses while any structural finding
// remains, so a lock can never paper over a missing obligation.
func Lock(src *Source, m *Manifest, manifestPath string) ([]Finding, error) {
	if f := Audit(src, m, manifestPath, true); len(f) > 0 {
		return f, fmt.Errorf("lock refused: %d structural finding(s)", len(f))
	}
	reqSHA, err := FileSHA(filepath.Join(filepath.Dir(manifestPath), m.Requirements))
	if err != nil {
		return nil, err
	}
	m.RequirementsSHA256 = reqSHA
	m.PackageSpecSHA256 = hashLines(src.PackageSpec)
	for i := range m.Obligations {
		m.Obligations[i].ContractSHA256 = hashLines(src.Funcs[m.Obligations[i].Func].Contract)
	}
	for i := range m.Assumptions {
		m.Assumptions[i].ContractSHA256 = hashLines(src.Funcs[m.Assumptions[i].Func].Contract)
	}
	return nil, m.Save(manifestPath)
}
