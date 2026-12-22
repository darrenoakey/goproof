package main

import (
	"context"
	"errors"
	"fmt"
	"path"
	"slices"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

const (
	proved                 = "proved"
	counterexample         = "counterexample"
	abstractCounterexample = "abstract-counterexample"
	unknown                = "unknown"
	unsupported            = "unsupported"
	matched                = "matched"
	mismatch               = "mismatch"
	unported               = "unported"
	timedOut               = "timeout"
)

type position struct {
	File   string `json:"file"`
	Line   int    `json:"line"`
	Column int    `json:"column"`
}

func (p position) validFor(file string) bool {
	return p.File == file && p.Line > 0 && p.Column > 0
}

type functionResult struct {
	Function            string                  `json:"function"`
	Verdict             string                  `json:"verdict"`
	Position            position                `json:"position"`
	Reason              string                  `json:"reason,omitempty"`
	Callee              string                  `json:"callee,omitempty"`
	InfeasiblePureEntry bool                    `json:"infeasible_pure_entry,omitempty"`
	Parameters          []nativegobra.Parameter `json:"parameters,omitempty"`
	AbstractModel       []nativegobra.Parameter `json:"abstract_model,omitempty"`
	AbstractModelKind   string                  `json:"abstract_model_kind,omitempty"`
	UniversalEntries    []universalEntryResult  `json:"universal_entries,omitempty"`
	BlockedBy           string                  `json:"blocked_by,omitempty"`
	CallerObligations   *callerObligations      `json:"caller_obligations,omitempty"`
}

type callerObligations struct {
	Kind       string   `json:"kind"`
	Discharged int      `json:"discharged"`
	Modular    bool     `json:"modular"`
	Callees    []string `json:"callees"`
	Unaided    bool     `json:"-"` // one of these two is required below; Unaided is kept out of the pinned report format
	Possible   bool     `json:"promises_possible,omitempty"`
}

type universalEntryResult struct {
	Position position                `json:"position"`
	Status   string                  `json:"status"`
	Reason   string                  `json:"reason"`
	Witness  []nativegobra.Parameter `json:"witness,omitempty"`
}

type nativeDiagnostic struct {
	Kind     string   `json:"kind"`
	Position position `json:"position"`
	Message  string   `json:"message"`
}

type caseResult struct {
	fixture
	Status      string             `json:"status"`
	Detail      string             `json:"detail,omitempty"`
	Observed    []functionResult   `json:"observed_native,omitempty"`
	Diagnostics []nativeDiagnostic `json:"observed_diagnostics,omitempty"`
}

type report struct {
	GobraTag    string         `json:"gobra_tag"`
	GobraCommit string         `json:"gobra_commit"`
	Scope       string         `json:"scope"`
	Complete    bool           `json:"complete"`
	Counts      map[string]int `json:"counts"`
	Cases       []caseResult   `json:"cases"`
}

func replay(ctx context.Context, c corpus, budget time.Duration) report {
	r := report{GobraTag: c.GobraTag, GobraCommit: c.GobraCommit, Scope: "native frontend and solver; not wrapper parity", Counts: map[string]int{}}
	for _, f := range c.Cases {
		caseCtx, cancel := context.WithTimeout(ctx, budget)
		got := replayCase(caseCtx, f)
		cancel()
		r.Counts[got.Status]++
		r.Cases = append(r.Cases, got)
	}
	r.Complete = len(c.Cases) > 0 && r.Counts[matched] == len(c.Cases)
	return r
}

func replayCase(ctx context.Context, f fixture) caseResult {
	r := caseResult{fixture: f}
	finish := func(status, detail string) caseResult {
		if err := ctx.Err(); err != nil {
			status, detail = unknown, err.Error()
			if errors.Is(err, context.DeadlineExceeded) {
				status = timedOut
			}
		}
		r.Status, r.Detail = status, detail
		return r
	}
	if err := ctx.Err(); err != nil {
		return finish(unknown, err.Error())
	}
	name := strings.TrimSuffix(path.Base(f.Path), ".txt")
	var p *front.Program
	var err error
	if f.Reference != nil {
		name = f.Path
		if len(f.Reference.Flags) > 0 && !supportedReferenceFlags(f.Reference.Flags) {
			return finish(unported, "no native replay for the reference flags")
		}
		opts := front.RawOptions{}
		for _, flag := range f.Reference.Flags {
			if flag == "--overflow" {
				opts.Overflow = true
			}
			if flag == "--int32" {
				opts.Int32 = true
			}
		}
		p, err = front.LoadGobraSnapshot(name, f.source, opts)
	} else {
		// Adaptations use fixed 64-bit int, independent of the runner's host.
		p, err = front.LoadFilesForArch(map[string][]byte{name: f.source}, "amd64")
	}
	if err != nil {
		var rejected *front.RawTypeErrors
		if f.Reference != nil && errors.As(err, &rejected) {
			for _, d := range rejected.Diagnostics() {
				r.Diagnostics = append(r.Diagnostics, nativeDiagnostic{Kind: "type_error", Position: position{d.Position.Filename, d.Position.Line, d.Position.Column}, Message: d.Message})
			}
			code, detail := compareTypeErrors(f, r.Diagnostics)
			return finish(code, detail)
		}
		return finish(unsupported, err.Error())
	}
	prover := nativegobra.NewProver(p.Functions)
	for _, fn := range p.Functions {
		if err := ctx.Err(); err != nil {
			return finish(unknown, err.Error())
		}
		out := prover.Prove(ctx, fn.Name)
		pos := position{File: out.Position.Filename, Line: out.Position.Line, Column: out.Position.Column}
		if pos.File == name {
			pos.File = f.Path
		}
		got := functionResult{Function: fn.Name, Verdict: out.Status, Position: pos, Reason: out.Reason, Callee: out.Callee, InfeasiblePureEntry: out.InfeasiblePureEntry, Parameters: out.Parameters, AbstractModel: out.AbstractModel, AbstractModelKind: out.AbstractModelKind, BlockedBy: out.BlockedBy}
		if c := out.CallerObligations; c != nil {
			got.CallerObligations = &callerObligations{Kind: c.Kind, Discharged: c.Discharged, Modular: c.Modular, Callees: c.Callees, Unaided: c.Unaided, Possible: c.Possible}
		}
		for _, q := range out.UniversalEntries {
			p := position{File: q.Position.Filename, Line: q.Position.Line, Column: q.Position.Column}
			if p.File == name {
				p.File = f.Path
			}
			got.UniversalEntries = append(got.UniversalEntries, universalEntryResult{p, q.Status, q.Reason, q.Witness})
		}
		r.Observed = append(r.Observed, got)
	}
	for _, out := range r.Observed {
		abstractOracle := f.Reference != nil && out.Verdict == abstractCounterexample
		infeasibleNegative := isObservedInfeasibleCall(f.Reference, out, r.Observed)
		conditionalOracle := f.Reference != nil && f.Reference.Verdict == "verified" && verifiedConditional(out, f.Path)
		modularOracle := verifiedCallerWithPinnedDependency(f, out, r.Observed)
		if out.Verdict != proved && out.Verdict != counterexample && !abstractOracle && !infeasibleNegative && !conditionalOracle && !modularOracle {
			return finish(unknown, fmt.Sprintf("%s: %s (%s)", out.Function, out.Verdict, out.Reason))
		}
	}
	if f.Reference != nil {
		status, detail := compareReference(f, r.Observed)
		return finish(status, detail)
	}
	if err := compare(f.Expected, r.Observed); err != nil {
		return finish(mismatch, err.Error())
	}
	return finish(matched, "explicit native verdicts and positions matched")
}

// Supported raw diagnostics map concrete assertion, overflow and call-requires
// failures to their source site. Historical backend selectors do not change
// the source semantics and are never passed to the native prover.
func compareReference(f fixture, observed []functionResult) (string, string) {
	r := f.Reference
	if flags := r.Flags; len(flags) != 0 && !supportedReferenceFlags(flags) {
		return unported, "no native replay for the reference flags"
	}
	if r.Verdict == "verified" && len(r.Diagnostics) == 0 {
		for _, got := range observed {
			if got.Verdict != proved && !verifiedConditional(got, f.Path) {
				return mismatch, fmt.Sprintf("%s: reference verified, native got %s (%s)", got.Function, got.Verdict, got.Reason)
			}
		}
		if len(observed) != 0 {
			for _, got := range observed {
				if verifiedConditional(got, f.Path) {
					return matched, "native obligations match under declared assumptions; retains replayed infeasible entry, no unconditional proof"
				}
			}
			return matched, "all functions proved from the pinned raw source"
		}
		return mismatch, "no raw functions checked"
	}
	if r.Verdict != "verification-failure" || len(r.Diagnostics) == 0 {
		return unported, "no native mapping for the reference verdict"
	}
	for _, want := range r.Diagnostics {
		if (want.Kind != "assert_error:assertion_error" && want.Kind != "assert_error" && want.Kind != "integer_overflow_error" && want.Kind != "precondition_error" && want.Kind != "shift_precondition_error" && want.Kind != "assignment_error:seq_index_exceeds_length_error" && !permissionKind(want.Kind)) || want.Line < 1 || want.Column < 0 {
			return unported, "no native mapping for a reference diagnostic"
		}
	}
	remaining := append([]diagnostic(nil), r.Diagnostics...)
	for _, got := range observed {
		if got.Verdict == proved || isObservedInfeasibleCall(r, got, observed) || verifiedCallerWithPinnedDependency(f, got, observed) {
			continue
		}
		idx := -1
		if (got.Verdict == counterexample || got.Verdict == abstractCounterexample) && got.Position.validFor(f.Path) {
			for i, want := range remaining {
				if referenceKindMatches(want.Kind, referenceDiagnostic(r, got)) && want.Line == got.Position.Line &&
					(want.Column == 0 || want.Column == got.Position.Column) &&
					(idx < 0 || want.Column != 0) {
					idx = i
				}
			}
		}
		if idx < 0 {
			return mismatch, fmt.Sprintf("%s: unmatched %s (%s) at %s:%d:%d", got.Function, got.Verdict, got.Reason,
				got.Position.File, got.Position.Line, got.Position.Column)
		}
		remaining = append(remaining[:idx], remaining[idx+1:]...)
	}
	if len(remaining) != 0 {
		return mismatch, fmt.Sprintf("%d expected source diagnostic(s) not observed", len(remaining))
	}
	return matched, "native counterexample(s) matched the pinned raw language diagnostics; no backend option parity"
}

// A checked raw conditional implication can match the pinned upstream
// "verified" contract verdict, not a native unconditional proof or any
// negative oracle. Require the separately retained refutation evidence.
// An independently checked modular caller is only accounted for on a
// negative raw checked oracle that also expects the callee's *separate*
// diagnostic. This does not reclassify the caller as unconditional proof,
// excuse missing exact errors, or accept any generic blocked outcome.
func verifiedCallerWithPinnedDependency(f fixture, out functionResult, all []functionResult) bool {
	r := f.Reference
	evidence := out.CallerObligations
	if r == nil || r.Verdict != "verification-failure" || len(r.Flags) != 0 && !slices.Contains(r.Flags, "--overflow") || out.Verdict != unknown || out.BlockedBy == "" ||
		evidence == nil || !evidence.Modular || !evidence.Unaided && !evidence.Possible || evidence.Kind != "proved-under-callee-contracts" || evidence.Discharged <= 0 || !slices.Contains(evidence.Callees, out.BlockedBy) {
		return false
	}
	seen := map[string]bool{}
	for _, callee := range evidence.Callees {
		if seen[callee] || callee == out.Function {
			return false
		}
		seen[callee] = true
		accounted := false
		for _, actual := range all {
			if actual.Function != callee || !actual.Position.validFor(f.Path) {
				continue
			}
			if actual.Verdict == proved && callee != out.BlockedBy {
				accounted = true
				break
			}
			if actual.Verdict != counterexample && sliceLoopDiagnostic(actual) == "" || len(actual.Parameters)+len(actual.AbstractModel) == 0 {
				continue
			}
			for _, d := range r.Diagnostics {
				if actualDiagnostic(actual) == d.Kind && actual.Position.Line == d.Line && (d.Column == 0 || actual.Position.Column == d.Column) {
					accounted = true
					break
				}
			}
			if accounted {
				break
			}
		}
		if !accounted {
			return false
		}
	}
	return true
}

func verifiedConditional(out functionResult, path string) bool {
	if out.Verdict != nativegobra.ConditionalProof || out.AbstractModelKind != "universal-requires" || !out.Position.validFor(path) || len(out.AbstractModel) == 0 {
		return false
	}
	refuted := false
	for _, q := range out.UniversalEntries {
		if !q.Position.validFor(path) {
			return false
		}
		switch q.Status {
		case proved:
		case counterexample:
			if len(q.Witness) == 0 {
				return false
			}
			refuted = true
		default:
			return false
		}
	}
	return refuted
}

func compare(expected, observed []functionResult) error {
	if len(expected) == 0 || len(observed) != len(expected) {
		return fmt.Errorf("expected %d checked function(s), observed %d", len(expected), len(observed))
	}
	remaining := make(map[string]functionResult, len(expected))
	for _, e := range expected {
		remaining[e.Function] = e
	}
	for _, got := range observed {
		want, ok := remaining[got.Function]
		if !ok {
			return fmt.Errorf("unexpected or duplicate function %s", got.Function)
		}
		delete(remaining, got.Function)
		if (got.Verdict != proved && got.Verdict != counterexample) || got.Verdict != want.Verdict {
			return fmt.Errorf("%s: expected %s, got %s", got.Function, want.Verdict, got.Verdict)
		}
		if got.Position != want.Position {
			return fmt.Errorf("%s: expected %s:%d:%d, got %s:%d:%d", got.Function, want.Position.File, want.Position.Line, want.Position.Column, got.Position.File, got.Position.Line, got.Position.Column)
		}
		if want.Reason != "" && got.Reason != want.Reason {
			return fmt.Errorf("%s: expected reason %q, got %q", got.Function, want.Reason, got.Reason)
		}
	}
	return nil
}

func supportedReferenceFlags(flags []string) bool {
	if len(flags) == 1 {
		return flags[0] == "--overflow"
	}
	if len(flags) != 2 {
		return false
	}
	if flags[0] == "--backend" {
		return flags[1] == "SILICON" || flags[1] == "CARBON"
	}
	return (flags[0] == "--overflow" && flags[1] == "--int32") || (flags[1] == "--overflow" && flags[0] == "--int32")
}

// A replayed mathematical cut refutes Gobra's checked-loop obligation,
// not an actual Go execution. This mapping is confined to the raw pinned
// --overflow oracle; the exact source site and multiplicity are still
// compared by compareReference. Other abstract results are not upgraded.
// Some pinned upstream regression annotations specify only the top-level
// assertion ID. Accept that spelling only for the specific plain assertion
// failure this frontend actually emitted, never a permission or call error.
func referenceKindMatches(want, got string) bool {
	return want == got || want == "assert_error" && got == "assert_error:assertion_error" ||
		want == "contract_not_well_formed" && got == "contract_not_well_formed:division_by_zero" ||
		want == "assignment_error" && got == "assignment_error:permission_error" ||
		want == "postcondition_error" && got == "postcondition_error:permission_error" ||
		want == "invariant_preservation_error" && got == "invariant_preservation_error:assertion_error"
}

// permissionDiagnostics maps the permission lanes' exact failure reasons
// to Gobra's. A reason missing here matches nothing.
var permissionDiagnostics = map[string]string{
	"assertion: record field read requires positive permission":  "assert_error:permission_error",
	"assignment: record field read requires positive permission": "assignment_error:permission_error",
	"record field write requires full permission":                "assignment_error:permission_error",
	"contract is not well-formed: division by zero":              "contract_not_well_formed:division_by_zero",
	"contract is not well-formed: negative permission":           "contract_not_well_formed:negative_permission_error",
	"heap read needs positive permission":                        "assignment_error:permission_error",
	"heap write needs full permission":                           "assignment_error:permission_error",
	"permission postcondition acc exceeds held permission":       "postcondition_error:permission_error",
	"loop invariant is not established":                          "invariant_establishment_error:assertion_error",
	"loop invariant is not preserved":                            "invariant_preservation_error:assertion_error",
	"loop measure may not decrease":                              "loop_termination_error",
	"loop function postcondition":                                "postcondition_error:assertion_error",
	"slice contract is not well-formed: permission":              "contract_not_well_formed:permission_error",
	"slice invariant is not well-formed: permission":             "invariant_not_well_formed:permission_error",
	"slice invariant is not established":                         "invariant_establishment_error:assertion_error",
	"slice invariant is not established: permission":             "invariant_establishment_error:permission_error",
	"slice invariant is not preserved":                           "invariant_preservation_error:assertion_error",
	"slice invariant is not preserved: permission":               "invariant_preservation_error:permission_error",
	"slice access needs permission":                              "assignment_error:permission_error",
	"slice assertion: permission":                                "assert_error:permission_error",
	"slice call precondition":                                    "precondition_error:assertion_error",
	"slice call precondition: permission":                        "precondition_error:permission_error",
	"slice postcondition":                                        "postcondition_error:assertion_error",
	"slice postcondition: permission":                            "postcondition_error:permission_error",
	"permission postcondition":                                   "postcondition_error:assertion_error",
}

// sliceLoopDiagnostic names a failure met from an arbitrary loop state, which is
// what Gobra checks. The solution was replayed, but it is not an execution.
func sliceLoopDiagnostic(got functionResult) string {
	if got.Verdict != abstractCounterexample || got.AbstractModelKind != "gobra-slice-loop" && got.AbstractModelKind != "gobra-loop-state" || len(got.AbstractModel) == 0 {
		return ""
	}
	if got.Reason == "assertion" {
		return "assert_error:assertion_error"
	}
	return permissionDiagnostics[got.Reason]
}

func permissionKind(kind string) bool {
	return kind == "assert_error:permission_error" || kind == "assignment_error:permission_error" || kind == "contract_not_well_formed" || kind == "invariant_not_well_formed:permission_error" || kind == "invariant_preservation_error" || kind == "assignment_error" || kind == "postcondition_error"
}

func referenceDiagnostic(r *reference, got functionResult) string {
	if got.Verdict == abstractCounterexample && got.AbstractModelKind == "gobra-array-search-exit" {
		if len(r.Flags) != 0 || got.Reason != "assertion" || len(got.Parameters) != 0 || got.Callee != "" || len(got.AbstractModel) < 3 {
			return ""
		}
		return "assert_error:assertion_error"
	}
	if got.Verdict == abstractCounterexample && got.AbstractModelKind == "gobra-checked-loop-head" {
		if !slices.Contains(r.Flags, "--overflow") || len(got.Parameters) != 0 || len(got.AbstractModel) == 0 || got.Callee != "" || !strings.HasPrefix(got.Reason, "integer overflow:") {
			return ""
		}
		for _, p := range got.AbstractModel {
			if strings.Contains(p.Name, "#") && p.Value != "" {
				return "integer_overflow_error"
			}
		}
		return ""
	}
	return actualDiagnostic(got)
}

func actualDiagnostic(got functionResult) string {
	if kind := sliceLoopDiagnostic(got); kind != "" {
		return kind
	}
	if got.Verdict == counterexample && (got.AbstractModelKind == "heap-mathematical" || got.AbstractModelKind == "mathematical") {
		if kind := permissionDiagnostics[got.Reason]; kind != "" {
			return kind
		}
	}
	if got.Verdict == counterexample && got.Reason == "raw array assignment: index exceeds length" && got.AbstractModelKind == "mathematical" && len(got.AbstractModel) > 0 && len(got.Parameters) == 0 {
		return "assignment_error:seq_index_exceeds_length_error"
	}
	if got.Verdict == abstractCounterexample && got.Reason != "assertion" {
		return ""
	}
	if got.Callee != "" {
		return "precondition_error"
	}
	if got.Reason == "shift count may be negative" && got.Verdict == counterexample {
		return "shift_precondition_error"
	}
	if got.Reason == "assertion" {
		return "assert_error:assertion_error"
	}
	if strings.HasPrefix(got.Reason, "integer overflow:") || strings.HasPrefix(got.Reason, "heap integer overflow:") {
		return "integer_overflow_error"
	}
	return ""
}

// Compare exact multisets of diagnostics. The older reference metadata can
// omit a column but never a line or kind. Match known columns first so a
// line-only expectation cannot steal a more specific match.
func compareTypeErrors(f fixture, observed []nativeDiagnostic) (string, string) {
	// Some pins file an upstream type_error annotation under the broader
	// "verification-failure" verdict. The diagnostic kinds decide: every pinned
	// one must be a type error, and their sites must match exactly.
	if v := f.Reference.Verdict; v != "type-error" && v != "verification-failure" || len(f.Reference.Diagnostics) == 0 {
		return mismatch, "unexpected native type rejection"
	}
	wants := slices.Clone(f.Reference.Diagnostics)
	slices.SortStableFunc(wants, func(a, b diagnostic) int { return b.Column - a.Column })
	for _, w := range wants {
		if w.Kind != "type_error" || w.Line <= 0 || w.Column < 0 {
			return unported, "no native mapping for this frontend diagnostic"
		}
	}
	if len(wants) != len(observed) {
		return mismatch, fmt.Sprintf("expected %d type diagnostics, got %d", len(wants), len(observed))
	}
	used := make([]bool, len(observed))
	for _, want := range wants {
		found := false
		for i, got := range observed {
			if !used[i] && want.Kind == got.Kind && got.Position.validFor(f.Path) && want.Line == got.Position.Line && (want.Column == 0 || want.Column == got.Position.Column) {
				used[i] = true
				found = true
				break
			}
		}
		if !found {
			return mismatch, fmt.Sprintf("type diagnostic %s missing at %s:%d:%d", want.Kind, f.Path, want.Line, want.Column)
		}
	}
	return matched, fmt.Sprintf("all %d pinned type-error sites matched", len(wants))
}

// A solver-proven infeasible pure entry does not become a proof. The
// reference expects caller diagnostics, not an error within that definition.
// Account for it only when a real negative names that exact callee; the
// reference comparison still requires the exact kind, site and multiplicity.
func isObservedInfeasibleCall(r *reference, got functionResult, all []functionResult) bool {
	if r == nil || r.Verdict != "verification-failure" || got.Verdict != unknown || !got.InfeasiblePureEntry {
		return false
	}
	for _, caller := range all {
		if caller.Verdict == counterexample && caller.Callee == got.Function && actualDiagnostic(caller) == "precondition_error" {
			return true
		}
	}
	return false
}
