package main

import (
	"bytes"
	"context"
	"encoding/json"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"
)

func TestExpectedReadsAnnotationsAsSilverDoes(t *testing.T) {
	for _, c := range []struct {
		name, src, want string
		ignored, fails  bool
	}{
		{name: "next line", src: "//:: ExpectedOutput(type_error)\nx\n", want: "type_error at 2"},
		{name: "over comments", src: "  //:: ExpectedOutput(assert_error:assertion_error)\n// a\n\tassert false", want: "assert_error:assertion_error at 3"},
		{name: "blank line is a line", src: "//:: ExpectedOutput(type_error)\n\nx", want: "type_error at 2"},
		{name: "specification comment is a line", src: "//:: ExpectedOutput(type_error)\n//@ x\ny", want: "type_error at 2"},
		{name: "a space before the colons is a comment", src: "// :: IgnoreFile(/gobra/issue/1/)\nx"},
		{name: "ignored", src: "//:: IgnoreFile(/gobra/issue/1/)\r\nx", ignored: true},
		{name: "two on one line", src: "//:: ExpectedOutput(a_error)\n//:: ExpectedOutput(b_error:c)\nx", want: "a_error at 3,b_error:c at 3"},
		{name: "no space", src: "//::ExpectedOutput(type_error)\nx", fails: true},
		{name: "unknown", src: "//:: MissingOutput(type_error, /gobra/issue/1/)\nx", fails: true},
		{name: "about nothing", src: "x\n//:: ExpectedOutput(type_error)", fails: true},
		{name: "two kinds", src: "//:: ExpectedOutput(type_error)\nx\n//:: ExpectedOutput(assert_error)\ny", fails: true},
	} {
		x, err := expected([]byte(c.src))
		var got []string
		for _, a := range x.Annotations {
			got = append(got, a.String())
		}
		if (err != nil) != c.fails || !c.fails && (strings.Join(got, ",") != c.want || x.Ignored != c.ignored) {
			t.Errorf("%s: got %v, ignored %v, error %v", c.name, got, x.Ignored, err)
		}
	}
}

func TestAnnotationAccepts(t *testing.T) {
	for _, c := range []struct {
		key, value, id string
		want           bool
	}{
		{"assert_error", "", "assert_error", true},
		{"assert_error", "", "assert_error:assertion_error", true},
		{"assert_error", "assertion_error", "assert_error:assertion_error", true},
		{"assert_error", "assertion_error", "assert_error:assertion_error:more", true},
		{"assert_error", "assertion_error", "assert_error", false},
		{"assert_error", "permission_error", "assert_error:assertion_error", false},
		{"assert", "", "assert_error", false},
	} {
		if got := (annotation{3, c.key, c.value}).accepts(3, c.id); got != c.want {
			t.Errorf("%s:%s and %s: got %v", c.key, c.value, c.id, got)
		}
	}
	if (annotation{3, "type_error", ""}).accepts(4, "type_error") {
		t.Error("an annotation accepted an error on another line")
	}
}

func TestDeclaredMembers(t *testing.T) {
	src := `package p
type F func(int) int
type I interface { m() }
ghost
pure func a() int { return 1 }
func (x T) b() {
	g := func() {}
}
// func no() {}
decreases
trusted func c()
(T) implements I { (x T) m() { x.m() } }
pred p(x int) { x > 0 }
`
	d := declaredMembers([]byte(src))
	if d.others != 2 || !d.specified {
		t.Errorf("got %+v; want two types and a contract", d)
	}
	if !maps.Equal(d.functions, map[int]int{5: 1, 6: 1, 11: 1}) || !maps.Equal(d.bodies, map[int]int{13: 1}) || d.proofs != 1 || d.contracts != 0 {
		t.Errorf("got %+v; want functions on lines 5, 6 and 11, a predicate on 13, one proof and no contract", d)
	}
	// Methods with a contract are found wherever the interface is. A predicate without a
	// body has no check, and in a clause implements makes no proof.
	for text, want := range map[string]declarations{
		"type I interface {\n\trequires n > 0 &&\n\t\tn < 5\n\tensures r == struct{ x int }{n}.x\n\tm(n int) (r int)\n\tplain()\n\tghost\n\tdecreases\n\tpure g() bool\n\tpred p()\n\tJ\n}\n": {contracts: 2, others: 1, specified: true},
		"type I interface { requires true; m() }\n":                            {contracts: 1, others: 1, specified: true},
		"func f() {\n\tvar x interface {\n\t\tensures true\n\t\tm()\n\t}\n}\n": {functions: map[int]int{2: 1}, contracts: 1, specified: true},
		"pred p(x int)\n\nghost pred (t T) q() {\n\ttrue\n}\n":                 {bodies: map[int]int{4: 1}},
		"requires f implements s\nfunc g() {\n}\n":                             {functions: map[int]int{3: 1}, specified: true},
		"func a() {}; func b() {}\n":                                           {functions: map[int]int{2: 2}},
	} {
		got := declaredMembers([]byte("package p\n" + text))
		if got.others != want.others || got.specified != want.specified || got.proofs != want.proofs || got.contracts != want.contracts ||
			!maps.Equal(got.functions, want.functions) || !maps.Equal(got.bodies, want.bodies) {
			t.Errorf("%q: got %+v, want %+v", text, got, want)
		}
	}
	grouped := "package p\nimport \"a\"\nconst (\n\tx = (1 +\n\t\t2)\n\ty, z = 1, 2\n)\ntype ()\nghost type G struct {\n\tx int\n}\n"
	if got := declaredMembers([]byte(grouped)); got.others != 4 {
		t.Errorf("got %+v, want no member and the import, two lines of constants and G", got)
	}
	for text, want := range map[string]bool{
		"const c = 1\ntype T struct { x int }\ntype I interface { m() }\n": false,
		"type I interface {\n\trequires n > 0\n\tm(n int)\n}\n":            true,
		"var x int = 1\n": true,
	} {
		if got := declaredMembers([]byte("package p\n" + text)); got.specified != want {
			t.Errorf("%q: got %+v", text, got)
		}
	}
	// A package without anything to prove agrees only if all it has was checked.
	const listed = `,"members":[{"kind":"const","file":"a.gobra"}]`
	for _, c := range []struct{ src, members, want string }{
		{"package p\n", "", classAgree},
		{"package p\nconst c = 1\n", listed, classAgree},
		{"package p\nconst c = 1\n", "", classUndecided},
		{"package p\nconst c = 1\n", `,"members":[{"kind":"const","file":"b.gobra"}]`, classUndecided},
		{"package p\nconst c = 1\ntype T struct{}\n", listed, classUndecided},
		{"package p\ntype I interface {\n\tensures false\n\tm()\n}\n", listed, classUndecided},
		{"package p\nfunc f() {\n}\n", listed, classUndecided},
	} {
		sum := sha256Hex([]byte(c.src))
		o := observation{SHA256: sum, Ended: endedExit, Report: json.RawMessage(`{"schema":"` + nativeSchema + `","verdict":"proved","sources":[{"name":"a.gobra","sha256":"` + sum + `"}]` + c.members + `}`)}
		if got := compareRun("a.gobra", []byte(c.src), expectation{}, o); got.Class != c.want {
			t.Errorf("%q with %s: %+v", c.src, c.members, got)
		}
	}
}

const (
	surveyWrong = "package p\nfunc f() {\n\t//:: ExpectedOutput(assert_error:assertion_error)\n\tassert false\n}\nfunc g() {\n}\n"
	surveyRight = "package p\nfunc f() {\n}\nfunc g() {\n}\n"
)

type reported struct {
	f, g   string
	errors string // JSON
	exit   int
}

func (r reported) observation(src string) observation {
	verdict := []string{"proved", "refuted", "undecided"}[r.exit]
	if r.errors == "" {
		r.errors = "[]"
	}
	functions := `{"function":"f","kind":"function","file":"a.gobra","imported":false,"needed":false,"status":"` + r.f + `","line":2}`
	if r.g != "" {
		functions += `,{"function":"g","kind":"function","file":"a.gobra","imported":false,"needed":false,"status":"` + r.g + `","line":` + map[bool]string{true: "6", false: "4"}[src == surveyWrong] + `}`
	}
	sum := sha256Hex([]byte(src))
	return observation{SHA256: sum, Ended: endedExit, Exit: r.exit, Report: json.RawMessage(`{"schema":"` + nativeSchema + `","verdict":"` + verdict +
		`","exit_code":` + string(rune('0'+r.exit)) + `,"sources":[{"name":"a.gobra","sha256":"` + sum + `"}],"functions":[` + functions + `],"errors":` + r.errors + `}`)}
}

// withImported adds an imported function f with a status, from a file of the same base
// name, on the line where the verified file has its own f. The verdict needs it.
func withImported(o observation, status string) observation {
	o.Report = json.RawMessage(strings.Replace(string(o.Report), `"functions":[`, `"functions":[{"function":"f","kind":"function","file":"a.gobra","status":"`+status+`","line":2,"imported":true,"needed":true},`, 1))
	return o
}

func TestCompareClasses(t *testing.T) {
	const at4 = `[{"kind":"assert_error:assertion_error","file":"a.gobra","line":4}]`
	const twice = `[{"kind":"assert_error:assertion_error","file":"a.gobra","line":4},{"kind":"assert_error:assertion_error","file":"a.gobra","line":4}]`
	const at7 = `[{"kind":"assert_error:assertion_error","file":"a.gobra","line":7}]`
	const elsewhere = `[{"kind":"assert_error:assertion_error","file":"b.gobra","line":4}]`
	changed := func(o observation, f func(*observation)) observation { f(&o); return o }
	for _, c := range []struct {
		name, src  string
		o          observation
		class      string
		falseProof bool
	}{
		{"proved", surveyRight, reported{"proved", "proved", "", 0}.observation(surveyRight), classAgree, false},
		{"refuted at the site", surveyWrong, reported{"refuted", "proved", at4, 1}.observation(surveyWrong), classAgree, false},
		{"one annotation for two errors", surveyWrong, reported{"refuted", "proved", twice, 1}.observation(surveyWrong), classAgree, false},
		{"false proof", surveyWrong, reported{"proved", "proved", "", 0}.observation(surveyWrong), classDisagree, true},
		{"false proof of one function", surveyWrong, reported{"proved", "undecided", "", 2}.observation(surveyWrong), classUndecided, true},
		{"undecided is not agreement", surveyWrong, reported{"undecided", "proved", "", 2}.observation(surveyWrong), classUndecided, false},
		{"refused function listed, exit 0", surveyRight, reported{"proved", "undecided", "", 0}.observation(surveyRight), classUndecided, false},
		// An imported file may have the name of the verified one. Its functions neither
		// contradict a proof nor stand in for a function of the file that was left out.
		{"an imported contract in a file of the same name", surveyRight, withImported(reported{"proved", "proved", "", 0}.observation(surveyRight), "contract-only"), classAgree, false},
		{"an imported contract instead of a function", surveyRight, withImported(reported{"proved", "", "", 0}.observation(surveyRight), "contract-only"), classUndecided, false},
		{"an imported proof instead of a function", surveyRight, withImported(reported{"proved", "", "", 0}.observation(surveyRight), "proved"), classUndecided, false},
		{"an imported proof where the file is refuted", surveyWrong, withImported(reported{"refuted", "proved", at4, 1}.observation(surveyWrong), "proved"), classAgree, false},
		{"refused function left out, exit 0", surveyRight, reported{"proved", "", "", 0}.observation(surveyRight), classUndecided, false},
		{"wrong place", surveyWrong, reported{"refuted", "refuted", at7, 1}.observation(surveyWrong), classDisagree, false},
		{"refuted without an annotation", surveyRight, reported{"refuted", "proved", at4, 1}.observation(surveyRight), classDisagree, false},
		{"only the line matches", surveyWrong, reported{"refuted", "proved", elsewhere, 1}.observation(surveyWrong), classUndecided, false},
		{"time", surveyRight, observation{Ended: endedTime}, classUndecided, false},
		{"memory", surveyRight, observation{Ended: endedMemory}, classUndecided, false},
		{"signal", surveyRight, observation{Ended: endedSignal, Exit: 11}, classCrashed, false},
		{"panic", surveyRight, observation{Ended: endedExit, Exit: 2, Stderr: "panic: x\n"}, classCrashed, false},
		{"no report", surveyRight, observation{Ended: endedExit}, classUndecided, false},
		{"no report of a wrong file, exit 0", surveyWrong, observation{Ended: endedExit}, classUndecided, true},
		{"other bytes", surveyRight, changed(reported{"proved", "proved", "", 0}.observation(surveyRight), func(o *observation) { o.SHA256 = "00" }), classUndecided, false},
		{"exit differs from the report", surveyRight, changed(reported{"proved", "proved", "", 0}.observation(surveyRight), func(o *observation) { o.Exit = 1 }), classUndecided, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			x, err := expected([]byte(c.src))
			if err != nil {
				t.Fatal(err)
			}
			got := compareRun("dir/a.gobra", []byte(c.src), x, c.o)
			if got.Class != c.class || got.FalseProof != c.falseProof {
				t.Errorf("got %+v", got)
			}
		})
	}
	src := "package p\n// ##(--overflow)\nfunc f() {\n}\n"
	x, err := expected([]byte(src))
	if err != nil {
		t.Fatal(err)
	}
	if got := compareRun("a.gobra", []byte(src), x, reported{"proved", "", "", 0}.observation(src)); got.Class != classUndecided || got.Cause != "option" {
		t.Errorf("an option that was not applied: %+v", got)
	}
}

// A report of another version is refused with both versions, and a function of which the
// report does not say whether it is imported is never taken for one of the file.
func TestReportOfAnotherVersionIsRefused(t *testing.T) {
	edit := func(o observation, old, new string) observation {
		if !strings.Contains(string(o.Report), old) {
			t.Fatalf("%s is not in %s", old, o.Report)
		}
		o.Report = json.RawMessage(strings.ReplaceAll(string(o.Report), old, new))
		return o
	}
	const v1 = "goproof-native-package-v1"
	const at4 = `[{"kind":"assert_error:assertion_error","file":"a.gobra","line":4}]`
	for _, c := range []struct {
		name, src  string
		r          reported
		falseProof bool
	}{
		{"would agree", surveyRight, reported{"proved", "proved", "", 0}, false},
		{"would agree, refuted", surveyWrong, reported{"refuted", "proved", at4, 1}, false},
		{"undecided", surveyWrong, reported{"undecided", "proved", "", 2}, false},
		{"proved against an annotation", surveyWrong, reported{"proved", "proved", "", 0}, true}, // by the exit status alone
	} {
		x, err := expected([]byte(c.src))
		if err != nil {
			t.Fatal(err)
		}
		o := c.r.observation(c.src)
		got := compareRun("a.gobra", []byte(c.src), x, edit(o, nativeSchema, v1))
		if got.Class != classUndecided || got.Cause != "report-version" || got.FalseProof != c.falseProof || got.Undecided != nil ||
			!strings.Contains(got.Detail, v1) || !strings.Contains(got.Detail, nativeSchema) {
			t.Errorf("%s, version 1: %+v", c.name, got)
		}
		for _, field := range []string{`"imported":false,`, `"needed":false,`, `"kind":"function",`} {
			got = compareRun("a.gobra", []byte(c.src), x, edit(o, field, ""))
			if got.Class != classUndecided || got.Cause != "contradictory-report" || got.FalseProof != c.falseProof {
				t.Errorf("%s, without %s: %+v", c.name, field, got)
			}
		}
	}
	// The survey stops at the first such report and keeps no row of it.
	dir := t.TempDir()
	verifier := filepath.Join(dir, "verifier")
	script := "#!/bin/sh\necho '{\"schema\":\"" + v1 + "\"}' > \"$5\"\n"
	if err := os.WriteFile(verifier, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "a.gobra"), []byte(surveyRight), 0o600); err != nil {
		t.Fatal(err)
	}
	f := surveyFile{Path: "a.gobra", SHA256: sha256Hex([]byte(surveyRight))}
	s := &survey{corpus: surveyCorpus{root: dir}, files: []surveyFile{f}, out: filepath.Join(dir, "out"), verifier: verifier, decider: "v",
		bounds: bounds{Solve: time.Second, Wall: 10 * time.Second, Memory: 256 << 20, Sample: 20 * time.Millisecond}}
	if err := s.runAll(context.Background(), s.files, 1, &bytes.Buffer{}); err == nil || !strings.Contains(err.Error(), v1) || !strings.Contains(err.Error(), nativeSchema) {
		t.Errorf("the survey went on: %v", err)
	}
	if _, err := s.row(f); err == nil {
		t.Error("a row was kept")
	}
	// The verifier of this tree writes the version that is read here.
	src, err := os.ReadFile("../goproof-native/package.go")
	if err != nil || !strings.Contains(string(src), `packageSchema = "`+nativeSchema+`"`) {
		t.Errorf("goproof-native does not write %s (%v)", nativeSchema, err)
	}
}

// An import that the verdict needs and that failed is never passed over, whatever the
// exit status. It takes an agreement away and leaves a disagreement as it is.
func TestNeededImportThatFailedIsNoAgreement(t *testing.T) {
	const at4 = `[{"kind":"assert_error:assertion_error","file":"a.gobra","line":4}]`
	const at7 = `[{"kind":"assert_error:assertion_error","file":"a.gobra","line":7}]`
	proved, refuted := reported{"proved", "proved", "", 0}, reported{"refuted", "proved", at4, 1}
	for _, c := range []struct {
		name, src     string
		r             reported
		status, class string
		cause         string
	}{
		{"proved", surveyRight, proved, "proved", classAgree, ""},
		{"contract only", surveyRight, proved, "contract-only", classAgree, ""},
		{"refuted, exit 0", surveyRight, proved, "refuted", classUndecided, "contradictory-report"},
		{"undecided, exit 0", surveyRight, proved, "undecided", classUndecided, "contradictory-report"},
		{"proved, exit 1", surveyWrong, refuted, "proved", classAgree, ""},
		{"refuted, exit 1", surveyWrong, refuted, "refuted", classUndecided, "import-not-proved"},
		{"undecided, exit 1", surveyWrong, refuted, "undecided", classUndecided, "import-not-proved"},
		{"refuted, another error at exit 1", surveyWrong, reported{"refuted", "refuted", at7, 1}, "refuted", classDisagree, "unexpected-error"},
		{"refuted, exit 2", surveyRight, reported{"proved", "proved", "", 2}, "refuted", classUndecided, "native"},
	} {
		x, err := expected([]byte(c.src))
		if err != nil {
			t.Fatal(err)
		}
		o := withImported(c.r.observation(c.src), c.status)
		if got := compareRun("a.gobra", []byte(c.src), x, o); got.Class != c.class || got.Cause != c.cause || got.FalseProof {
			t.Errorf("%s: %+v", c.name, got)
		}
		if c.class != classUndecided || c.r.exit == 2 {
			continue
		}
		// An import that nothing needs may be undecided, as in the older route.
		o.Report = json.RawMessage(strings.Replace(string(o.Report), `"needed":true`, `"needed":false`, 1))
		if got := compareRun("a.gobra", []byte(c.src), x, o); got.Class != classAgree {
			t.Errorf("%s, not needed: %+v", c.name, got)
		}
	}
}

// withEntries is a report of exit 0, or of exit 2 if a function is not proved, with these
// entries of a.gobra: KIND NAME LINE STATUS.
func withEntries(src string, entries ...string) observation {
	exit, verdict := 0, "proved"
	var functions []map[string]any
	for _, e := range entries {
		w := strings.Split(e, " ")
		line, err := strconv.Atoi(w[2])
		if err != nil {
			panic(err)
		}
		if w[3] != "proved" {
			exit, verdict = 2, "undecided"
		}
		functions = append(functions, map[string]any{"kind": w[0], "function": w[1], "line": line, "status": w[3], "file": "a.gobra", "imported": false, "needed": false})
	}
	sum := sha256Hex([]byte(src))
	b, err := json.Marshal(map[string]any{"schema": nativeSchema, "verdict": verdict, "exit_code": exit, "functions": functions,
		"sources": []map[string]string{{"name": "a.gobra", "sha256": sum}}})
	if err != nil {
		panic(err)
	}
	return observation{SHA256: sum, Ended: endedExit, Exit: exit, Report: b}
}

// Nothing that native made up stands in for a member of the file, and no member for another.
func TestNoEntryStandsInForAMemberOfAnotherKind(t *testing.T) {
	const src = `package p

type I interface {
	ensures r > 0
	m() (r int)
}

func a() {
}

func b() {
}

pred q(x int) { x > 0 }

T implements I
`
	all := []string{"function a 8 proved", "function b 11 proved", "predicate q 14 proved", "contract m 4 proved", "proof T.m 16 proved"}
	if got := compareRun("a.gobra", []byte(src), expectation{}, withEntries(src, all...)); got.Class != classAgree {
		t.Errorf("everything is listed: %+v", got)
	}
	for i, e := range all {
		for _, instead := range []string{"", "contract n 5 proved", "outline p.outline@9:2 9 proved", "check c 1 proved", "function c 1 proved", "proof T.n 16 proved"} {
			if instead != "" && strings.Fields(instead)[0] == strings.Fields(e)[0] && !strings.HasPrefix(e, "function") {
				continue // checks of one kind are told apart by their number only
			}
			entries := slices.Delete(slices.Clone(all), i, i+1)
			if instead != "" {
				entries = append(entries, instead)
			}
			got := compareRun("a.gobra", []byte(src), expectation{}, withEntries(src, entries...))
			if got.Class != classUndecided || got.Cause != "members-left-out" {
				t.Errorf("%q instead of %q: %+v", instead, e, got)
			}
		}
	}
}

// A method is listed with its receiver, which is not how its declaration is written.
func TestFalseProofOfAMethod(t *testing.T) {
	const src = `package p

type T struct{ x int }

func (t *T) m() {
	//:: ExpectedOutput(assert_error:assertion_error)
	assert false
}

func g(n int) {
	//:: ExpectedOutput(assert_error:assertion_error)
	assert n == 0
}
`
	x, err := expected([]byte(src))
	if err != nil {
		t.Fatal(err)
	}
	for m, want := range map[string]bool{
		"function (*T).m 5 proved":        true,
		"function T.m 5 proved":           true,
		"function gpointer[T].m 5 proved": true,
		"function (*T).m 5 undecided":     false,
		"proof (*T).m 5 proved":           false, // that m keeps the contract of an interface, not that its body is right
	} {
		got := compareRun("a.gobra", []byte(src), x, withEntries(src, m, "function g 10 undecided"))
		if got.Class != classUndecided || got.FalseProof != want {
			t.Errorf("%s: %+v", m, got)
		}
	}
}

// What needs no proof is not asked for, and whatever may need one still is: each file that
// agrees is next to one that differs in little and lacks a proof (V8).
func TestOnlyWhatNeedsAProofIsAskedFor(t *testing.T) {
	const f = "func f() {\n}\n" // on line 2
	for _, c := range []struct{ name, text, class string }{
		{"a predicate without a body", "pred p(x int)\n", classAgree},
		{"a method predicate without a body", "pred (t *T) p(x int)\n", classAgree},
		{"a predicate with a body", "pred p(x int) { x > 0 }\n", classUndecided},
		{"a method predicate with a body", "ghost pred (t *T) p(x int) {\n\tx > 0\n}\n", classUndecided},
		{"one without and one with a body", "pred p(x int)\npred q(x int) { x > 0 }\n", classUndecided},

		{"implements in a clause", "requires c implements s\nfunc g() {\n}\n", classUndecided}, // g is not listed
		{"implements after a clause", "type I interface { m() }\nrequires true\nfunc f() {\n}\nT implements I\n", classUndecided},

		{"any", "T implements any\n", classAgree},
		{"any, declared here with a method", "type any interface { m() }\nT implements any\n", classUndecided},
		{"an empty interface", "type I interface {}\nT implements I\n", classAgree},
		{"predicates only", "type I interface {\n\tpred p()\n\tghost pred q(x int)\n}\n(*T) implements I\n", classAgree},
		{"one method", "type I interface {\n\tpred p()\n\tm()\n}\n(*T) implements I\n", classUndecided},
		{"one method after implements", "T implements I\ntype I interface { m() }\n", classUndecided},
		{"one ghost method with a contract", "type I interface {\n\trequires true\n\tghost pure m() bool\n}\nT implements I\n", classUndecided},
		{"embedded, predicates only", "type (\n\tA interface { pred p() }\n\tI interface {\n\t\tA\n\t\tpred p()\n\t}\n)\nT implements I {\n}\n", classAgree},
		{"embedded, one method", "type (\n\tA interface { m() }\n\tB interface { A }\n\tI interface {\n\t\tB\n\t\tpred p()\n\t}\n)\nT implements I {\n}\n", classUndecided},
		{"embedded, not in the file", "type I interface { A }\nT implements I\n", classUndecided},
		{"embedded, of a package", "type I interface { q.A }\nT implements I\n", classUndecided},
		{"embedded in itself", "type I interface { J }\ntype J interface { I }\nT implements I\n", classUndecided},
		{"not in the file", "T implements I\n", classUndecided},
		{"of a package", "type I interface {}\nT implements I.I\n", classUndecided},
		{"another name for one", "type I = interface {}\nT implements I\n", classUndecided},
		{"declared twice", "type I interface { m() }\ntype I interface {}\nT implements I\n", classUndecided},
		{"another one of the name in a function", "type I interface { m() }\nfunc f() {\n\ttype I interface {}\n}\nT implements I\n", classUndecided},
		{"two, one with a method", "type I interface {}\ntype J interface { m() }\nT implements I\nT implements J\n", classUndecided},
	} {
		src, entries := "package p\n"+f+c.text, []string{"function f 2 proved"}
		if at := strings.Index(c.text, "func f("); at >= 0 {
			src = "package p\n" + c.text
			entries = []string{"function f " + strconv.Itoa(2+strings.Count(c.text[:at], "\n")) + " proved"}
		}
		// Contracts in interfaces are no matter here.
		for range declaredMembers([]byte(src)).contracts {
			entries = append(entries, "contract m 9 proved")
		}
		got := compareRun("a.gobra", []byte(src), expectation{}, withEntries(src, entries...))
		if got.Class != c.class || c.class == classUndecided && got.Cause != "members-left-out" {
			t.Errorf("%s: %+v", c.name, got)
		}
	}
	// implements in a clause, with every function listed.
	src := "package p\nrequires c implements s &&\n\td implements s\nfunc g() {\n}\n"
	if got := compareRun("a.gobra", []byte(src), expectation{}, withEntries(src, "function g 4 proved")); got.Class != classAgree {
		t.Errorf("implements in a clause: %+v", got)
	}
}

func TestReceiptsRefuseWhatChanged(t *testing.T) {
	bundle := filepath.Join(t.TempDir(), "b.json")
	ds := []decision[int]{{"a", "1", 7}, {"b", "2", 8}}
	inputs := []receiptInput{{"a", "1"}, {"b", "2"}}
	fresh := func() {
		if err := commit(bundle, ds, "o", "v"); err != nil {
			t.Fatal(err)
		}
	}
	fresh()
	if got, err := consume[int](bundle, inputs, "o", "v"); err != nil || !slices.Equal(got, ds) {
		t.Fatalf("the right bundle: %v, %v", got, err)
	}
	for name, try := range map[string]func() error{
		"input changed": func() error {
			_, err := consume[int](bundle, []receiptInput{{"a", "1"}, {"b", "3"}}, "o", "v")
			return err
		},
		"inputs reordered": func() error {
			_, err := consume[int](bundle, []receiptInput{{"b", "2"}, {"a", "1"}}, "o", "v")
			return err
		},
		"input added": func() error {
			_, err := consume[int](bundle, append(slices.Clone(inputs), receiptInput{"c", "3"}), "o", "v")
			return err
		},
		"options changed":  func() error { _, err := consume[int](bundle, inputs, "p", "v"); return err },
		"verifier changed": func() error { _, err := consume[int](bundle, inputs, "o", "w"); return err },
		"withdrawn": func() error {
			if err := withdraw(bundle); err != nil {
				t.Fatal(err)
			}
			_, err := consume[int](bundle, inputs, "o", "v")
			return err
		},
		"bundle truncated": func() error {
			if err := os.WriteFile(bundle, []byte("[]"), 0o600); err != nil {
				t.Fatal(err)
			}
			_, err := consume[int](bundle, inputs, "o", "v")
			return err
		},
	} {
		fresh()
		if try() == nil {
			t.Errorf("%s: accepted", name)
		}
	}
}

// The programs below stand for a process that misbehaves, not for a verifier:
// they show that the bounds hold.
func TestObserveBounds(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "a.gobra")
	if err := os.WriteFile(file, []byte(surveyRight), 0o600); err != nil {
		t.Fatal(err)
	}
	b := bounds{Solve: time.Second, Wall: 2 * time.Second, Memory: 256 << 20, Sample: 20 * time.Millisecond}
	for _, c := range []struct {
		name, script, ended string
		exit                int
		memory              int64
	}{
		{"exit", "exit 2", endedExit, 2, b.Memory},
		{"time", "while :; do :; done", endedTime, 0, b.Memory},
		{"memory", "while :; do :; done", endedMemory, 0, 1},
		{"signal", "kill -SEGV $$", endedSignal, 11, b.Memory},
	} {
		t.Run(c.name, func(t *testing.T) {
			program := filepath.Join(t.TempDir(), "program")
			if err := os.WriteFile(program, []byte("#!/bin/sh\n"+c.script+"\n"), 0o700); err != nil {
				t.Fatal(err)
			}
			limits := b
			limits.Memory = c.memory
			began := time.Now()
			o, err := observe(context.Background(), program, file, dir, limits)
			if err != nil || o.Ended != c.ended || o.Exit != c.exit || time.Since(began) > 10*time.Second {
				t.Errorf("got %+v, %v after %s", o, err, time.Since(began))
			}
		})
	}
}

func TestListedSelectsInOrderAndRefusesTheRest(t *testing.T) {
	active := []surveyFile{{Path: "a/x.gobra"}, {Path: "b/y.gobra"}, {Path: "c/z.go"}}
	name := filepath.Join(t.TempDir(), "list.txt")
	write := func(text string) {
		if err := os.WriteFile(name, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("# a comment\n\nb/y.gobra\tfrontend\na/x.gobra\tsolver\n")
	got, err := listed(name, active)
	if err != nil || len(got) != 2 || got[0].Path != "b/y.gobra" || got[1].Path != "a/x.gobra" {
		t.Errorf("got %v, %v", got, err)
	}
	for _, text := range []string{"d/w.gobra\n", "b/y.gobra\nb/y.gobra\n", "# nothing\n"} {
		write(text)
		if _, err := listed(name, active); err == nil {
			t.Errorf("%q was accepted", text)
		}
	}
}

func TestSummaryNeverCountsUndecidedAsAgreement(t *testing.T) {
	row := func(class string, falseProof bool) decision[surveyRow] {
		return decision[surveyRow]{Label: "a.gobra", Value: surveyRow{comparison: comparison{Class: class, FalseProof: falseProof}}}
	}
	for _, c := range []struct {
		rows       []decision[surveyRow]
		all, wrong bool
	}{
		{nil, false, false},
		{[]decision[surveyRow]{row(classAgree, false)}, true, false},
		{[]decision[surveyRow]{row(classAgree, false), row(classUndecided, false)}, false, false},
		{[]decision[surveyRow]{row(classUndecided, true)}, false, true},
		{[]decision[surveyRow]{row(classCrashed, false)}, false, true},
	} {
		var out bytes.Buffer
		if all, wrong, err := summarize(&out, c.rows); err != nil || all != c.all || wrong != c.wrong {
			t.Errorf("%v: all %v, wrong %v, %v", c.rows, all, wrong, err)
		}
	}
}
