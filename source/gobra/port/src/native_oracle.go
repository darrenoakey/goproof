// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.

// Opt-in typed observation of the pinned Gobra Verify pipeline. Not a CLI mode.
package gobra

import (
	"fmt"
	"sync"

	"gobra-direct/backend"
	"gobra-direct/frontend"
	"gobra-direct/reporting"
	"gobra-direct/util"
)

type NativeOracleResult struct {
	Version           int                 `json:"version"`
	CaseID            string              `json:"case_id"`
	Status            string              `json:"status"`
	Complete          bool                `json:"complete"`
	Stage             string              `json:"stage"`
	SelectedPackageID string              `json:"selected_package_id"`
	InputConfig       *NativeOracleConfig `json:"input_config"`
	EffectiveConfig   *NativeOracleConfig `json:"effective_config"`
	BackendWork       *NativeBackendWork  `json:"backend_work"`
	Diagnostics       []NativeDiagnostic  `json:"diagnostics"`
	Reports           []NativeReport      `json:"reports"`
	InfraType         string              `json:"infrastructure_type,omitempty"`
}

type NativeOracleConfig struct {
	Packages                  []NativeOraclePackage `json:"packages"`
	IncludeDirs               []string              `json:"include_dirs"`
	ProjectRoot               string                `json:"project_root"`
	ModuleName                string                `json:"module_name"`
	TaskName                  string                `json:"task_name"`
	LogLevel                  string                `json:"log_level"`
	Backend                   string                `json:"backend"`
	BackendExplicit           bool                  `json:"backend_explicit"`
	Z3APIMode                 bool                  `json:"z3_api_mode"`
	Z3Exe                     *string               `json:"z3_exe"`
	AssertTimeout             *int                  `json:"assert_timeout"`
	PackageTimeout            string                `json:"package_timeout"`
	ShouldParse               bool                  `json:"should_parse"`
	ShouldTypeCheck           bool                  `json:"should_type_check"`
	ShouldDesugar             bool                  `json:"should_desugar"`
	ShouldEncode              bool                  `json:"should_encode"`
	ShouldVerify              bool                  `json:"should_verify"`
	ShouldChop                bool                  `json:"should_chop"`
	CheckConsistency          bool                  `json:"check_consistency"`
	CacheParserAndTypeChecker bool                  `json:"cache_parser_and_type_checker"`
	NoStreamErrors            bool                  `json:"no_stream_errors"`
}

type NativeOraclePackage struct {
	ID         string   `json:"id"`
	UniquePath string   `json:"unique_path"`
	Name       string   `json:"name"`
	IsBuiltIn  bool     `json:"is_built_in"`
	Sources    []string `json:"sources"`
}

// NativeBackendWork observes backend calls, not a guarantee that each body was
// checked. A zero-program chopping result may be successful in the pinned
// oracle while making no verification call.
type NativeBackendWork struct {
	Mode       string `json:"mode"`
	Planned    int    `json:"planned"`
	Dispatched int    `json:"dispatched"`
}

type NativeDiagnostic struct {
	ID       string          `json:"id"`
	Position *NativePosition `json:"position"`
}

type NativePosition struct {
	File   *string `json:"file"`
	Line   int     `json:"line"`
	Column int     `json:"column"`
}

type NativeReport struct {
	Name string `json:"name"`
	Text string `json:"text"`
}

// NativeOracleConfigSnapshot reports an already-resolved configuration. It
// orders package keys for transport only and preserves each source slice and
// include-dir order. It does not re-read, normalize or synthesize fixture paths.
func NativeOracleConfigSnapshot(config frontend.Config) NativeOracleConfig {
	out := NativeOracleConfig{
		Packages: []NativeOraclePackage{}, IncludeDirs: append([]string{}, config.IncludeDirs...),
		ProjectRoot: config.ProjectRoot, ModuleName: config.ModuleName, TaskName: config.TaskName,
		LogLevel: config.LogLevel.Name(), Backend: string(config.BackendOrDefault()),
		BackendExplicit: config.Backend != nil, Z3APIMode: config.Z3APIMode,
		PackageTimeout: config.PackageTimeout.String(), ShouldParse: config.ShouldParse,
		ShouldTypeCheck: config.ShouldTypeCheck, ShouldDesugar: config.ShouldDesugar,
		ShouldEncode: config.ShouldViperEncode, ShouldVerify: config.ShouldVerify,
		ShouldChop: config.ShouldChop, CheckConsistency: config.CheckConsistency,
		CacheParserAndTypeChecker: config.CacheParserAndTypeChecker, NoStreamErrors: config.NoStreamErrors,
	}
	if config.Z3Exe != nil {
		exe := *config.Z3Exe
		out.Z3Exe = &exe
	}
	if config.AssertTimeout != nil {
		ms := *config.AssertTimeout
		out.AssertTimeout = &ms
	}
	for _, pkg := range sortedPackages(config) {
		names := []string{}
		for _, source := range config.PackageInfoInputMap[pkg] {
			names = append(names, source.Name())
		}
		out.Packages = append(out.Packages, NativeOraclePackage{pkg.ID(), pkg.UniquePath, pkg.Name, pkg.IsBuiltIn, names})
	}
	return out
}

type nativeOracleObservation struct {
	mu            sync.Mutex
	stage         string
	effective     *NativeOracleConfig
	backendWork   *NativeBackendWork
	unavailable   bool
	reports       []NativeReport
	reportFailure string
}

func (o *nativeOracleObservation) observe(stage string, cfg *frontend.Config) {
	o.mu.Lock()
	defer o.mu.Unlock()
	o.stage = stage
	if stage == "config" && cfg != nil {
		snapshot := NativeOracleConfigSnapshot(*cfg)
		o.effective = &snapshot
	}
	if stage == "verify" && cfg != nil && cfg.ShouldVerify {
		o.unavailable = backend.CheckViperBackend(cfg.BackendOrDefault()) != nil
	}
}

func (o *nativeOracleObservation) observeDispatch(mode string, planned, dispatched int) {
	o.mu.Lock()
	defer o.mu.Unlock()
	o.backendWork = &NativeBackendWork{Mode: mode, Planned: planned, Dispatched: dispatched}
}

// nativeStringifyReporter mirrors GobraTests.StringifyReporter (pinned upstream)
// plus opt-in observation. On a panic it records the failure and rethrows.
type nativeStringifyReporter struct{ observation *nativeOracleObservation }

func (nativeStringifyReporter) Name() string { return "StringifyReporter" }
func (r nativeStringifyReporter) Report(msg reporting.GobraMessage) {
	defer func() {
		if p := recover(); p != nil {
			r.observation.mu.Lock()
			if r.observation.reportFailure == "" {
				r.observation.reportFailure = fmt.Sprintf("%T", p)
			}
			r.observation.mu.Unlock()
			panic(p)
		}
	}()
	text := msg.String()
	report := NativeReport{Name: msg.Name(), Text: text}
	r.observation.mu.Lock()
	r.observation.reports = append(r.observation.reports, report)
	r.observation.mu.Unlock()
}

// VerifyForNativeOracle uses the same resolved configuration and Verify pipeline
// as normal Gobra. The caller explicitly chooses the wait policy; use
// DefaultPackageTimeout for upstream cases awaiting Duration.Inf. A finite wait
// does not cancel a running verification; its caller owns process isolation and
// cleanup. Non-stringify mode keeps the actual supplied reporter (e.g. Noop).
func (g *Gobra) VerifyForNativeOracle(caseID string, pkg *frontend.PackageInfo, cfg frontend.Config, executor util.GobraExecutionContext, stringify bool, waitTimeout frontend.PackageTimeout) (out NativeOracleResult) {
	out = NativeOracleResult{
		Version: 1, CaseID: caseID, Status: "infrastructure_error", Stage: "config",
		Diagnostics: []NativeDiagnostic{}, Reports: []NativeReport{},
	}
	o := &nativeOracleObservation{stage: "config"}
	defer func() {
		if failure := recover(); failure != nil {
			out.Status, out.Complete = "infrastructure_error", false
			out.InfraType = fmt.Sprintf("%T", failure)
		}
		o.mu.Lock()
		defer o.mu.Unlock()
		out.Stage, out.EffectiveConfig = o.stage, o.effective
		out.BackendWork = o.backendWork
		out.Reports = append(out.Reports, o.reports...)
		if o.reportFailure != "" {
			out.Status, out.Complete, out.InfraType = "infrastructure_error", false, o.reportFailure
		}
		if out.Status == "reject" && o.unavailable && len(out.Diagnostics) == 1 && out.Diagnostics[0].ID == "config_error" {
			out.Status = "unavailable"
		}
	}()
	if pkg == nil {
		out.InfraType = "missing_selected_package"
		return
	}
	out.SelectedPackageID = pkg.ID()
	input := NativeOracleConfigSnapshot(cfg)
	out.InputConfig = &input
	if stringify {
		cfg.Reporter = nativeStringifyReporter{o}
	}
	value, timedOut := awaitResult(g.verifyWithObserver(pkg, cfg, executor, o.observe, o.observeDispatch), waitTimeout)
	if timedOut {
		// This is the caller's wait expiring, not a returned Gobra result.
		// Do not synthesize per-member diagnostics or interrupt the pipeline.
		out.Status = "timeout"
		return
	}
	if value.Failure != nil {
		out.InfraType = fmt.Sprintf("%T", value.Failure)
		return
	}

	if failure, ok := value.Result.(reporting.Failure); ok {
		out.Status, out.Complete = "reject", true
		hasTimeout, hasException := false, false
		for _, err := range failure.Errors() {
			d := NativeDiagnostic{ID: err.ID()}
			if pos := err.Position(); pos != nil {
				d.Position = &NativePosition{Line: pos.Line(), Column: pos.Column()}
				if f := pos.File(); f != nil {
					path := f.String()
					d.Position.File = &path
				}
			}
			out.Diagnostics = append(out.Diagnostics, d)
			switch err.(type) {
			case *reporting.TimeoutError:
				hasTimeout = true
			case *reporting.ExceptionError:
				hasException = true
			}
		}
		if hasException {
			out.Status, out.Complete, out.InfraType = "infrastructure_error", false, "GobraExceptionError"
		} else if hasTimeout {
			out.Status = "timeout"
		}
		return
	}
	switch value.Result {
	case reporting.Success:
		out.Status, out.Complete = "success", true
	case reporting.Skipped:
		out.Status, out.Complete = "skipped", true
	case reporting.Aborted:
		out.Status, out.Complete = "aborted", true
	default:
		out.InfraType = fmt.Sprintf("unrecognized_result:%T", value.Result)
	}
	return
}
