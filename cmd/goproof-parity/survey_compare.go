package main

import (
	"encoding/json"
	"fmt"
	"go/scanner"
	"go/token"
	"path"
	"regexp"
	"slices"
	"strings"
)

// The comparison of one native run with the annotations of one upstream file.
// docs/parity-lanes/review/COMPARISON.md states each rule and where upstream's
// test harness has it.

const (
	classAgree     = "agree"
	classDisagree  = "disagree"
	classUndecided = "undecided"
	classCrashed   = "crashed"
)

// annotation is an ExpectedOutput: an error with this id on this line.
type annotation struct {
	Line  int    `json:"line"`
	Key   string `json:"key"`
	Value string `json:"value,omitempty"`
}

func (a annotation) String() string {
	if a.Value == "" {
		return fmt.Sprintf("%s at %d", a.Key, a.Line)
	}
	return fmt.Sprintf("%s:%s at %d", a.Key, a.Value, a.Line)
}

// accepts is OutputAnnotationId.matches of Silver: without a value any reason
// will do, and what follows the second part of the error's id is not compared.
func (a annotation) accepts(line int, id string) bool {
	if a.Line != line {
		return false
	}
	parts := strings.Split(id, ":")
	if len(parts) == 1 {
		return a.Key == id && a.Value == ""
	}
	return a.Key == parts[0] && (a.Value == "" || a.Value == parts[1])
}

// typing reports an error that stops upstream before it verifies anything.
func typing(id string) bool { return id == "type_error" || id == "parser_error" }

// expectation is what upstream's annotations say about one file.
type expectation struct {
	Annotations []annotation
	Ignored     bool
	Options     []string // names of the options in ##(...), each once
}

func (x expectation) kind() string {
	if len(x.Annotations) == 0 {
		return "verified"
	}
	if k := x.Annotations[0].Key; typing(k) {
		return k
	}
	return "verification-error"
}

var (
	expectedOutputRE = regexp.MustCompile(`^ExpectedOutput\(([^:]*)(?::(.*))?\)$`)
	ignoreFileRE     = regexp.MustCompile(`^IgnoreFile\(/(?i:gobra)/issue/[0-9]+/\)$`)
	inFileOptionsRE  = regexp.MustCompile(`##\((.*)\)`)
)

// expected reads the annotations of a file as Silver's TestAnnotationParser
// does with Gobra's rule that //@ starts no comment. An annotation that is none
// of the two kinds in the pinned corpus is an error here, not a guess.
func expected(src []byte) (expectation, error) {
	var x expectation
	var pending []annotation
	for i, line := range strings.Split(string(src), "\n") {
		line = strings.TrimFunc(line, func(r rune) bool { return r <= ' ' })
		switch {
		case strings.HasPrefix(line, "//::"):
			text, ok := strings.CutPrefix(line, "//:: ")
			m := expectedOutputRE.FindStringSubmatch(text)
			switch {
			case ok && m != nil:
				pending = append(pending, annotation{Key: m[1], Value: m[2]})
			case ok && ignoreFileRE.MatchString(text):
				x.Ignored = true
			default:
				return x, fmt.Errorf("line %d: unknown annotation %q", i+1, line)
			}
		case strings.HasPrefix(line, "//") && !strings.HasPrefix(line, "//@"):
			// a comment: the annotation speaks about a later line
		default:
			for _, a := range pending {
				a.Line = i + 1
				x.Annotations = append(x.Annotations, a)
			}
			pending = nil
		}
	}
	if len(pending) != 0 {
		return x, fmt.Errorf("an annotation at the end of the file speaks about no line")
	}
	for _, a := range x.Annotations {
		if typing(a.Key) != typing(x.Annotations[0].Key) {
			return x, fmt.Errorf("type errors and verification errors are annotated in one file")
		}
	}
	for _, m := range inFileOptionsRE.FindAllSubmatch(src, -1) {
		for _, f := range strings.Fields(string(m[1])) {
			if strings.HasPrefix(f, "-") && !slices.Contains(x.Options, f) {
				x.Options = append(x.Options, f)
			}
		}
	}
	return x, nil
}

// nativeSchema is the one version of the reports of goproof-native that is read,
// its packageSchema. Another version may give a field another meaning.
const nativeSchema = "goproof-native-package-v2"

// version refuses a report of another version. A run without a report has none.
func (o observation) version() error {
	var r struct {
		Schema string `json:"schema"`
	}
	if len(o.Report) == 0 || json.Unmarshal(o.Report, &r) != nil || r.Schema == nativeSchema {
		return nil
	}
	return fmt.Errorf("the verifier wrote a report of version %q, and this survey reads only %q", r.Schema, nativeSchema)
}

// nativeReport is the part of a report of version nativeSchema that is compared.
type nativeReport struct {
	Schema  string `json:"schema"`
	Verdict string `json:"verdict"`
	Exit    int    `json:"exit_code"`
	Error   string `json:"error"`
	Sources []struct {
		Name   string `json:"name"`
		SHA256 string `json:"sha256"`
	} `json:"sources"`
	Options struct {
		FromFile []string `json:"from_file"`
	} `json:"options"`
	Functions []nativeFunction `json:"functions"`
	// Members is what was checked and needs no proof. That there is nothing to
	// prove is decided from the source, not from this list or its absence.
	Members []struct {
		Kind string `json:"kind"`
		File string `json:"file"`
	} `json:"members"`
	Errors []struct {
		Kind string `json:"kind"`
		File string `json:"file"`
		Line int    `json:"line"`
	} `json:"errors"`
}

type nativeFunction struct {
	Function string `json:"function"`
	File     string `json:"file"`
	Status   string `json:"status"`
	Reason   string `json:"reason"`
	Line     int    `json:"line"`
	Imported *bool  `json:"imported"` // nil: the report does not say, and is refused
	Needed   *bool  `json:"needed"`   // as Imported
}

// of reports whether f is a function of the verified file. File is a base name, which
// an imported file may share.
func (f nativeFunction) of(name string) bool {
	return f.Imported != nil && !*f.Imported && f.File == name
}

// missing reports whether f is an imported function that the verdict needs and that was
// not proved, nor its contract checked if nothing calls it.
func (f nativeFunction) missing() bool {
	return f.Imported != nil && *f.Imported && (f.Needed == nil || *f.Needed) && f.Status != "proved" && f.Status != "contract-only"
}

// comparison is the class of one file and why.
type comparison struct {
	Class      string   `json:"class"`
	FalseProof bool     `json:"false_proof"`
	Cause      string   `json:"cause,omitempty"` // a short name to count by
	Detail     string   `json:"detail,omitempty"`
	Undecided  []string `json:"undecided_functions,omitempty"`
}

// A Go program that dies of a panic exits with 2, as an undecided run does.
var goCrashRE = regexp.MustCompile(`(?m)^(panic: |fatal error: |runtime: |SIG[A-Z]+: )`)

// compareRun decides the class of one run. A false proof is looked for first and
// marked whatever the class is.
func compareRun(file string, src []byte, x expectation, o observation) comparison {
	var r nativeReport
	readable := len(o.Report) != 0 && json.Unmarshal(o.Report, &r) == nil
	c := classify(file, src, x, o, r, readable)
	readable = readable && o.version() == nil
	if readable {
		for _, f := range r.Functions {
			if f.Status == "undecided" {
				c.Undecided = append(c.Undecided, f.Function)
			}
		}
	}
	name := path.Base(file)
	if o.Ended == endedExit && o.Exit == 0 && len(x.Annotations) != 0 {
		c.FalseProof = true
		c.Detail = "proved, but upstream expects " + x.Annotations[0].String() + "; " + c.Detail
	} else if a, f, ok := provedOver(name, src, x, r); readable && ok {
		c.FalseProof = true
		c.Detail = fmt.Sprintf("function %s is proved, but upstream expects %s in its body; %s", f, a, c.Detail)
	}
	return c
}

func classify(file string, src []byte, x expectation, o observation, r nativeReport, readable bool) comparison {
	say := func(class, cause, format string, a ...any) comparison {
		return comparison{Class: class, Cause: cause, Detail: fmt.Sprintf(format, a...)}
	}
	switch {
	case o.Ended == endedTime || o.Ended == endedMemory:
		return say(classUndecided, o.Ended, "the run went over its %s bound", o.Ended)
	case o.Ended != endedExit || o.Exit < 0 || o.Exit > 2 || goCrashRE.MatchString(o.Stderr):
		return say(classCrashed, "crash", "%s %d: %s", o.Ended, o.Exit, firstLine(o.Stderr))
	case !readable:
		return say(classUndecided, "no-report", "exit %d without a readable report: %s", o.Exit, firstLine(o.Stderr))
	}
	if err := o.version(); err != nil {
		return say(classUndecided, "report-version", "%v", err)
	}
	name := path.Base(file)
	verdict := [...]string{"proved", "refuted", "undecided"}[o.Exit]
	if r.Exit != o.Exit || r.Verdict != verdict {
		return say(classUndecided, "contradictory-report", "exit %d, but the report has exit %d, verdict %q", o.Exit, r.Exit, r.Verdict)
	}
	for _, f := range r.Functions {
		if f.Imported == nil || f.Needed == nil {
			return say(classUndecided, "contradictory-report", "the report does not say whether function %s is imported, or whether it is needed", f.Function)
		}
	}
	if o.Exit == 2 {
		for _, f := range r.Functions {
			if r.Error == "" && (f.Status == "undecided" || f.missing()) {
				r.Error = f.Function + ": " + f.Reason
			}
		}
		return say(classUndecided, "native", "%s", firstLine(r.Error))
	}
	if len(r.Sources) != 1 || r.Sources[0].Name != name || r.Sources[0].SHA256 != o.SHA256 {
		return say(classUndecided, "contradictory-report", "the report is not about the bytes of this one file")
	}
	for _, option := range x.Options {
		if !slices.Contains(r.Options.FromFile, option) {
			return say(classUndecided, "option", "the file asks for %s and the report does not say it was applied", option)
		}
	}
	if o.Exit == 0 {
		own := 0
		for _, f := range r.Functions {
			if f.missing() {
				return say(classUndecided, "contradictory-report", "proved, but the imported function %s, which it needs, is %s", f.Function, f.Status)
			}
			if !f.of(name) {
				continue
			}
			if own++; f.Status != "proved" {
				return say(classUndecided, "contradictory-report", "proved, but function %s is %s", f.Function, f.Status)
			}
		}
		checked := 0
		for _, m := range r.Members {
			if m.File == name {
				checked++
			}
		}
		switch declared, others, specified := declaredMembers(src); {
		case own == 0 && checked < others:
			return say(classUndecided, "members-left-out", "proved without a function, but it lists %d of at least %d types, constants and imports of the file", checked, others)
		case own < declared || own == 0 && specified:
			return say(classUndecided, "members-left-out", "proved, but it lists %d of at least %d members of the file that need a proof", own, max(declared, 1))
		case len(r.Errors) != 0:
			return say(classUndecided, "contradictory-report", "proved, with %d functions and %d errors", own, len(r.Errors))
		case len(x.Annotations) != 0:
			return say(classDisagree, "proved", "%d annotated errors were not found", len(x.Annotations))
		}
		return comparison{Class: classAgree}
	}
	c := refuted(name, x, r, say)
	// Upstream checks what an import needs too, and reports its errors with those of
	// the file. The verdict of native does not: it is refuted by the file alone.
	if i := slices.IndexFunc(r.Functions, nativeFunction.missing); c.Class == classAgree && i >= 0 {
		return say(classUndecided, "import-not-proved", "every error is annotated, but the imported function %s, which it needs, is %s", r.Functions[i].Function, r.Functions[i].Status)
	}
	return c
}

// refuted is Silver's OutputMatcher: every error needs an annotation, one
// annotation serves any number of errors, and none may be left over.
func refuted(name string, x expectation, r nativeReport, say func(class, cause, format string, a ...any) comparison) comparison {
	if len(r.Errors) == 0 {
		return say(classUndecided, "contradictory-report", "refuted without an error")
	}
	used := make([]bool, len(x.Annotations))
	verification, elsewhere := true, ""
	for _, e := range r.Errors {
		i := slices.IndexFunc(x.Annotations, func(a annotation) bool { return a.accepts(e.Line, e.Kind) })
		if i < 0 {
			return say(classDisagree, "unexpected-error", "%s at %s:%d is not annotated", e.Kind, e.File, e.Line)
		}
		used[i] = true
		verification = verification && !typing(e.Kind)
		if e.File != name {
			elsewhere = fmt.Sprintf("%s at %s:%d", e.Kind, e.File, e.Line)
		}
	}
	if i := slices.Index(used, false); i >= 0 {
		open := slices.IndexFunc(r.Functions, func(f nativeFunction) bool { return f.of(name) && f.Status == "undecided" })
		if verification && open >= 0 {
			return say(classUndecided, "partly-decided", "%s is not found; function %s is undecided", x.Annotations[i], r.Functions[open].Function)
		}
		return say(classDisagree, "missing-error", "%s is not found", x.Annotations[i])
	}
	if elsewhere != "" {
		return say(classUndecided, "other-file", "%s matches an annotation of %s only by its line", elsewhere, name)
	}
	return comparison{Class: classAgree}
}

// provedOver finds a function that was proved although upstream expects a
// verification error in its body: between the line of func and the next line
// that starts with a closing brace.
func provedOver(name string, src []byte, x expectation, r nativeReport) (annotation, string, bool) {
	lines := strings.Split(string(src), "\n")
	for _, f := range r.Functions {
		if f.Status != "proved" || !f.of(name) || f.Line < 1 || f.Line > len(lines) || !strings.Contains(lines[f.Line-1], "func") || !strings.Contains(lines[f.Line-1], f.Function) {
			continue
		}
		end := f.Line
		for end < len(lines) && !strings.HasPrefix(lines[end], "}") {
			end++
		}
		for _, a := range x.Annotations {
			if !typing(a.Key) && a.Line > f.Line && a.Line <= end {
				return a, f.Function, true
			}
		}
	}
	return annotation{}, "", false
}

// declaredMembers counts what must be verified in a file, from its text alone:
// the functions and methods declared at the top level, also those without a
// body, the predicates and the implementation proofs. The verifier's own count is
// not trusted: it once left out the functions it had refused. others counts the
// types, constants and imports, a line of a group each. specified says that the
// file has something else to verify, such as the contract of an interface
// method or a global variable, so that a report which lists nothing is not enough.
func declaredMembers(src []byte) (count, others int, specified bool) {
	var s scanner.Scanner
	s.Init(token.NewFileSet().AddFile("", -1, len(src)), src, nil, 0) // errors: Gobra has more tokens than Go
	depth := 0
	starts := true
	group, before := false, token.SEMICOLON // inside type ( .. ) and its like
	for {
		_, tok, lit := s.Scan()
		if group && depth == 1 && (before == token.LPAREN || before == token.SEMICOLON) && tok != token.RPAREN && tok != token.SEMICOLON {
			others++
		}
		switch tok {
		case token.EOF:
			return count, others, specified
		case token.LBRACE, token.LPAREN, token.LBRACK:
			if depth == 0 && tok == token.LPAREN && (before == token.TYPE || before == token.CONST || before == token.IMPORT) {
				group = true
				others-- // the word was counted, and each line is
			}
			depth++
		case token.RBRACE, token.RPAREN, token.RBRACK:
			depth--
			group = group && depth > 0
		case token.TYPE, token.CONST, token.IMPORT:
			if depth == 0 && starts {
				others++
			}
		case token.FUNC:
			// A function type follows a name, =, or another type on its line.
			if depth == 0 && starts {
				count++
			}
		case token.IDENT:
			if depth == 0 && (lit == "implements" || lit == "pred" && starts) {
				count++
			}
			specified = specified || slices.Contains([]string{"requires", "ensures", "preserves", "decreases", "axiom", "initEnsures", "importRequires", "pkgInvariant"}, lit)
		case token.VAR:
			specified = specified || depth == 0
		}
		if depth == 0 {
			modifier := tok == token.IDENT && slices.Contains([]string{"ghost", "pure", "trusted", "opaque", "atomic"}, lit)
			starts = tok == token.SEMICOLON || starts && modifier
		}
		before = tok
	}
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	if len(s) > 300 {
		s = strings.ToValidUTF8(s[:300], "") + "..."
	}
	return s
}
