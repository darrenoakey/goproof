package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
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
	if got, others, specified := declaredMembers([]byte(src)); got != 5 || others != 2 || !specified {
		t.Errorf("got %d members, %d others, %v; want a, b, c, the proof and p, and two types", got, others, specified)
	}
	grouped := "package p\nimport \"a\"\nconst (\n\tx = (1 +\n\t\t2)\n\ty, z = 1, 2\n)\ntype ()\nghost type G struct {\n\tx int\n}\n"
	if got, others, _ := declaredMembers([]byte(grouped)); got != 0 || others != 4 {
		t.Errorf("got %d members and %d others, want none and the import, two lines of constants and G", got, others)
	}
	for text, want := range map[string]bool{
		"const c = 1\ntype T struct { x int }\ntype I interface { m() }\n": false,
		"type I interface {\n\trequires n > 0\n\tm(n int)\n}\n":            true,
		"var x int = 1\n": true,
	} {
		if got, _, specified := declaredMembers([]byte("package p\n" + text)); got != 0 || specified != want {
			t.Errorf("%q: got %d, %v", text, got, specified)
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
	functions := `{"function":"f","file":"a.gobra","imported":false,"needed":false,"status":"` + r.f + `","line":2}`
	if r.g != "" {
		functions += `,{"function":"g","file":"a.gobra","imported":false,"needed":false,"status":"` + r.g + `","line":` + map[bool]string{true: "6", false: "4"}[src == surveyWrong] + `}`
	}
	sum := sha256Hex([]byte(src))
	return observation{SHA256: sum, Ended: endedExit, Exit: r.exit, Report: json.RawMessage(`{"schema":"` + nativeSchema + `","verdict":"` + verdict +
		`","exit_code":` + string(rune('0'+r.exit)) + `,"sources":[{"name":"a.gobra","sha256":"` + sum + `"}],"functions":[` + functions + `],"errors":` + r.errors + `}`)}
}

// withImported adds an imported function f with a status, from a file of the same base
// name, on the line where the verified file has its own f. The verdict needs it.
func withImported(o observation, status string) observation {
	o.Report = json.RawMessage(strings.Replace(string(o.Report), `"functions":[`, `"functions":[{"function":"f","file":"a.gobra","status":"`+status+`","line":2,"imported":true,"needed":true},`, 1))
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
		for _, field := range []string{`"imported":false,`, `"needed":false,`} {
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
