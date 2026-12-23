package main

import (
	"encoding/json"
	"fmt"
	"go/scanner"
	"go/token"
	"maps"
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
	Kind     string `json:"kind"` // function, predicate, contract, proof, outline or check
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
		if f.Kind == "" || f.Imported == nil || f.Needed == nil {
			return say(classUndecided, "contradictory-report", "the report does not say what kind of entry %s is, whether it is imported, or whether it is needed", f.Function)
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
		var own []nativeFunction
		for _, f := range r.Functions {
			if f.missing() {
				return say(classUndecided, "contradictory-report", "proved, but the imported function %s, which it needs, is %s", f.Function, f.Status)
			}
			if !f.of(name) {
				continue
			}
			if own = append(own, f); f.Status != "proved" {
				return say(classUndecided, "contradictory-report", "proved, but function %s is %s", f.Function, f.Status)
			}
		}
		checked := 0
		for _, m := range r.Members {
			if m.File == name {
				checked++
			}
		}
		d := declaredMembers(src)
		missing := d.leftOut(own)
		switch {
		case len(own) == 0 && checked < d.others:
			return say(classUndecided, "members-left-out", "proved without a function, but it lists %d of at least %d types, constants and imports of the file", checked, d.others)
		case missing != "":
			return say(classUndecided, "members-left-out", "proved, but it does not list %s", missing)
		case len(own) == 0 && d.specified:
			return say(classUndecided, "members-left-out", "proved, but it lists nothing that was proved, and the file has something that needs a proof")
		case len(r.Errors) != 0:
			return say(classUndecided, "contradictory-report", "proved, with %d functions and %d errors", len(own), len(r.Errors))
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
		// A method is listed with its receiver, T.m or (*T).m: its name is what follows the last dot.
		short := f.Function[strings.LastIndexByte(f.Function, '.')+1:]
		if f.Status != "proved" || f.Kind != "function" && f.Kind != "" || !f.of(name) || f.Line < 1 || f.Line > len(lines) || !strings.Contains(lines[f.Line-1], "func") || !strings.Contains(lines[f.Line-1], short) {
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

// declarations is what a file has at its top level, from its text alone.
type declarations struct {
	functions map[int]int // how many func on a line
	bodies    map[int]int // how many predicates with a body on a line
	proofs    int         // implements of an interface that is not known to have no method
	contracts int         // methods of an interface with a contract, at any depth
	others    int         // see declaredMembers
	specified bool        // see declaredMembers
}

// leftOut names a declaration for which no entry of its own kind is in the report. A
// check that native made does not stand in for a function, nor a function for a check.
func (d declarations) leftOut(own []nativeFunction) string {
	at, count := map[string]map[int]int{"function": {}, "predicate": {}}, map[string]int{}
	for _, f := range own {
		count[f.Kind]++
		if lines, ok := at[f.Kind]; ok {
			lines[f.Line]++
		}
	}
	for _, k := range []struct {
		kind string
		want map[int]int
	}{{"function", d.functions}, {"predicate", d.bodies}} {
		for _, line := range slices.Sorted(maps.Keys(k.want)) {
			if at[k.kind][line] < k.want[line] {
				return fmt.Sprintf("the %s declared on line %d", k.kind, line)
			}
		}
	}
	if count["proof"] < d.proofs {
		return fmt.Sprintf("a proof for each of %d implements", d.proofs)
	}
	if count["contract"] < d.contracts {
		return fmt.Sprintf("a check for each of %d contracts in interfaces", d.contracts)
	}
	return ""
}

// clauseWords begin a clause of a contract, or a member that is one.
var clauseWords = []string{"requires", "ensures", "preserves", "decreases", "axiom", "initEnsures", "importRequires", "pkgInvariant"}

// memberModifiers stand in front of func, pred or the name of a method.
var memberModifiers = []string{"ghost", "pure", "trusted", "opaque", "atomic"}

// declaredMembers finds what must be verified in a file, from its text alone:
// the functions and methods declared at the top level, also those without a
// body, the predicates with one, the implementation proofs and the contracts in
// interfaces. A predicate without a body has nothing to check, and implements needs a
// proof only if the interface has a method: methodless says when that is certain.
// The verifier's own count is not trusted: it once left out the functions it had
// refused. others counts the types, constants and imports, a line of a group each.
// specified says that the file has something else to verify, such as the contract of an
// interface method or a global variable, so that a report which lists nothing is not enough.
func declaredMembers(src []byte) declarations {
	d := declarations{functions: map[int]int{}, bodies: map[int]int{}}
	var s scanner.Scanner
	file := token.NewFileSet().AddFile("", -1, len(src))
	s.Init(file, src, nil, 0) // errors: Gobra has more tokens than Go
	depth := 0
	starts := true
	group := false                                      // inside type ( .. ) and its like
	before, earlier := token.SEMICOLON, token.SEMICOLON // the last two tokens, the latest first
	clause, predicate := false, 0                       // in a clause at the top level; the line of a predicate whose body may follow
	var in []*interfaceText                             // for each open bracket, nil if it is not of an interface
	interfaces := map[string]*interfaceText{}
	var targets []string     // the interface of each implements, "" if it is not one name
	target := 0              // 1 after implements, 2 after the token that follows it
	name, declared := "", "" // the latest identifier; the type whose interface may follow
	for {
		pos, tok, lit := s.Scan()
		line := 0
		if tok != token.EOF {
			line = file.PositionFor(pos, false).Line
		}
		if group && depth == 1 && (before == token.LPAREN || before == token.SEMICOLON) && tok != token.RPAREN && tok != token.SEMICOLON {
			d.others++
		}
		if len(in) != 0 && in[len(in)-1] != nil && in[len(in)-1].method(tok, lit) {
			d.contracts++
		}
		if depth == 0 && starts && tok == token.IDENT && slices.Contains(clauseWords, lit) {
			clause = true
		}
		switch target {
		case 1:
			targets, target = append(targets, ""), 2
			if tok == token.IDENT {
				targets[len(targets)-1] = lit
			}
		case 2:
			if target = 0; tok != token.LBRACE && tok != token.SEMICOLON {
				targets[len(targets)-1] = "" // package.Name, or something else
			}
		}
		if tok == token.INTERFACE {
			declared = ""
			// type Name interface at the top level, alone or as a line of a group
			if before == token.IDENT && (depth == 0 && earlier == token.TYPE || depth == 1 && group && (earlier == token.LPAREN || earlier == token.SEMICOLON)) {
				declared = name
			}
		}
		switch tok {
		case token.EOF:
			for _, t := range targets {
				if !methodless(interfaces, t, nil) {
					d.proofs++
				}
			}
			return d
		case token.LBRACE, token.LPAREN, token.LBRACK:
			if depth == 0 && tok == token.LPAREN && (before == token.TYPE || before == token.CONST || before == token.IMPORT) {
				group = true
				d.others-- // the word was counted, and each line is
			}
			if depth == 0 && tok == token.LBRACE && predicate != 0 {
				d.bodies[predicate]++
				predicate = 0
			}
			depth++
			var i *interfaceText
			if tok == token.LBRACE && before == token.INTERFACE {
				i = &interfaceText{}
				if declared != "" {
					if interfaces[declared] != nil {
						i.methods = true // declared twice: nothing is certain
					}
					interfaces[declared] = i
				}
			}
			in = append(in, i)
		case token.RBRACE, token.RPAREN, token.RBRACK:
			depth--
			group = group && depth > 0
			in = in[:max(len(in)-1, 0)]
		case token.TYPE, token.CONST, token.IMPORT:
			if depth == 0 && starts {
				d.others++
			}
		case token.FUNC:
			// A function type follows a name, =, or another type on its line.
			if depth == 0 && starts {
				d.functions[line]++
			}
		case token.IDENT:
			switch {
			case depth != 0:
			case lit == "pred" && starts:
				predicate = line
			case lit == "implements" && !clause: // in a clause it is an assertion
				target = 1
			}
			name = lit
			d.specified = d.specified || slices.Contains(clauseWords, lit)
		case token.VAR:
			d.specified = d.specified || depth == 0
		}
		if depth == 0 {
			modifier := tok == token.IDENT && slices.Contains(memberModifiers, lit)
			starts = tok == token.SEMICOLON || starts && modifier
			if tok == token.SEMICOLON {
				clause, predicate = false, 0
			}
		}
		before, earlier = tok, before
	}
}

// methodless reports whether the interface of this name has no method for certain: it is
// any, or the file declares it once, and all it embeds has none either. path has the
// interfaces that embed it. Whatever is not in the file may have a method.
func methodless(interfaces map[string]*interfaceText, name string, path []string) bool {
	i := interfaces[name]
	if i == nil {
		return name == "any"
	}
	if i.methods || slices.Contains(path, name) {
		return false
	}
	return !slices.ContainsFunc(i.embeds, func(e string) bool { return !methodless(interfaces, e, append(path, name)) })
}

// interfaceText reads what is directly in the braces of an interface.
type interfaceText struct {
	begun    bool // after the first word of a clause, a method or an embedded name
	clause   bool // it is a clause
	contract bool // a clause was read, and the method it belongs to was not

	words   []string // of the entry that was begun; "" for what is no identifier
	embeds  []string // interfaces named alone
	methods bool     // has an entry that is neither a clause, a predicate nor an embedded name
}

// method reports whether tok ends a method with a contract.
func (i *interfaceText) method(tok token.Token, lit string) bool {
	switch {
	case tok == token.SEMICOLON || tok == token.RBRACE:
		ends := i.begun && !i.clause && i.contract
		switch {
		case !i.begun || i.clause || i.words[0] == "pred":
		case len(i.words) == 1 && i.words[0] != "":
			i.embeds = append(i.embeds, i.words[0])
		default:
			i.methods = true
		}
		i.words = nil
		i.contract = i.contract && !ends
		i.begun, i.clause = false, false
		return ends
	case !i.begun && tok == token.IDENT && slices.Contains(memberModifiers, lit):
	default:
		if !i.begun {
			i.begun = true
			i.clause = tok == token.IDENT && slices.Contains(clauseWords, lit)
			i.contract = i.contract || i.clause
		}
		if tok != token.IDENT {
			lit = ""
		}
		i.words = append(i.words, lit)
	}
	return false
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	if len(s) > 300 {
		s = strings.ToValidUTF8(s[:300], "") + "..."
	}
	return s
}
