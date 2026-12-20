package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestModularCallGate(t *testing.T) {
	dir := t.TempDir()
	source(t, dir, "go.mod", "module example.invalid/calls\n\ngo 1.23.0\n")
	source(t, dir, "REQUIREMENTS.md", "The gate checks the selected function and its local definitions.\n")
	source(t, dir, "goproof.spec.json", `{"package":"panel","requirements":"REQUIREMENTS.md","obligations":[{"id":"ROOT","func":"Root","requirement":"Rule"},{"id":"HELPER","func":"Helper","requirement":"Rule"}]}`)
	root := func(body string) string {
		return "package panel\n// goproof:obligation ROOT\n// @ ensures r\nfunc Root(x bool) (r bool) { " + body + " }\n"
	}
	helper := func(requires, ensures, body string) string {
		return "package panel\n// goproof:obligation HELPER\n// @ requires " + requires + "\n// @ ensures " + ensures + "\nfunc Helper(x bool) (r bool) { " + body + " }\n"
	}
	source(t, dir, "root.go", root("if x { return Helper(x) }; return true"))
	source(t, dir, "helper.go", helper("x", "r", "return x"))
	invoke(t, 0, "lock", "-dir", dir)
	reportPath := filepath.Join(dir, "proof-result.json")
	invoke(t, 0, "gate", "-dir", dir, "-report", reportPath)
	r, raw := readReport(t, reportPath)
	if r.Verdict != "proved" || r.Build == nil || !r.Build.OK || len(r.Results) != 2 || r.Results[0].Status != "proved" || r.Results[1].Status != "proved" {
		t.Fatalf("gate did not prove caller and definition: %s", raw)
	}

	// Only change the body: an unchanged, locked postcondition of a callee
	// with a broken implementation cannot prove the earlier caller row.
	source(t, dir, "helper.go", helper("x", "r", "return !x"))
	invoke(t, 2, "gate", "-dir", dir, "-report", reportPath)
	r, raw = readReport(t, reportPath)
	if len(r.Results) != 2 || r.Results[0].Status != "unknown" || r.Results[0].BlockedBy != "Helper" || r.Results[1].Status != "counterexample" || len(r.Results[0].Parameters) != 0 {
		t.Fatalf("false callee contract was trusted or misattributed: %s", raw)
	}

	source(t, dir, "helper.go", helper("x", "r", "return x"))
	source(t, dir, "root.go", root("return Helper(x)"))
	invoke(t, 1, "check", "-dir", dir, "-report", reportPath)
	r, raw = readReport(t, reportPath)
	if len(r.Results) != 2 || r.Results[0].Callee != "Helper" || r.Results[0].BlockedBy != "" || r.Results[0].Status != "counterexample" || r.Results[0].Reason != "callee precondition: Helper" || len(r.Results[0].Parameters) != 1 {
		t.Fatalf("unmet precondition was not diagnosed at its call site: %s", raw)
	}

	source(t, dir, "helper.go", helper("true", "true", "return true"))
	invoke(t, 0, "lock", "-dir", dir)
	out := invoke(t, 2, "check", "-dir", dir, "-report", reportPath)
	r, raw = readReport(t, reportPath)
	if len(r.Results) != 2 || r.Results[0].Status != "unknown" || r.Results[0].AbstractModelKind != "call" || len(r.Results[0].Parameters) != 0 || len(r.Results[0].AbstractModel) != 2 || !strings.Contains(out, "abstract call: $call1:Helper = false") {
		t.Fatalf("summary witness leaked as a concrete counterexample: %s\n%s", raw, out)
	}
}
