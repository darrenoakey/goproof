// Package front lowers a restricted scalar Go package with Gobra contracts to
// path-sensitive, checked-integer verification conditions. It performs no
// proving. Unsupported source is returned as an error, never a partial proof.
//
// The fragment includes Boolean and Go integer values (including defined
// types), local scalar assignments, branches and returns. Each function needs
// a postcondition and named scalar results. Contracts may contain comparisons,
// Boolean connectives and right-associative implication; postconditions see
// entry arguments and returned results; old(x) is supported for scalar input
// parameters in postconditions. Standalone body assertions are checked at
// their source position. Three-clause and condition-only for loops are
// verified by invariant induction (see loop.go). Invariants are arithmetic-
// free; goals that rely on the loop-head cut are marked Abstract. Range loops,
// break, continue, goto and labels are rejected. The only supported import is time, for
// which the running Go toolchain provides types and constants. Direct local
// calls in loop-free scalar functions use contracts, not inlining. General
// heap state and unrecognized Gobra annotations are rejected.
//
// Executable integer arithmetic must fit the Go type, even when Go itself
// would wrap. Assertion and postcondition arithmetic must also fit to justify
// its finite logical model; failures of those checks are not Go failures.
// Requires clauses cannot assume the result of potentially wrapping arithmetic.
package front

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"go/version"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"github.com/darrenoakey/goproof/internal/nativegobra/heap"
)

// Expr is an immutable, typed term. Width 0 denotes Boolean; otherwise Width
// is 8, 16, 32 or 64 and Signed selects two's-complement signed interpretation.
// Constants store low-order Bits, including 0/1 for Boolean. Variable names
// are unique within a function. Other operators use Args in source order.
//
// Arithmetic add/sub/mul/neg and conv return finite-width values. Separate
// *fits predicates assert that the mathematical result is representable;
// convfits takes a source expression and a zero constant of the target shape.
// Comparisons use the operand shape, including Signed, not the result shape.
type Expr struct {
	Op     string
	Width  int
	Signed bool
	Bits   uint64
	Name   string
	Args   []*Expr
	// Exact marks logical rather than machine arithmetic. The finite
	// encoding may only use this term after its model boundary is proved.
	Exact bool
	// MathInt marks unbounded raw inputs (heap or mathematical scalar mode)
	// that only the exact backend may interpret.
	MathInt bool
}

// Goal.Condition includes the implication from its execution/evaluation path.
// It must be true under all of the enclosing function's assumptions.
// Case is one part of a case split. Entry is what the whole of requires says.
// It is not an assumption, because a clause must not justify an earlier one:
// each goal states what is known at its own point.
type Case struct {
	Assumptions []*Expr
	Entry       *Expr
	Goals       []Goal
}

// Query is a conjunction over mathematical integers.
type Query struct {
	Inputs      []*Expr
	Assumptions []*Expr
	// Partial says that part of what is known is left out, such as the value of a
	// recursive function. No solution is then a proof as always, but a solution
	// means nothing. Only the prover of LoopVerification looks at it.
	Partial bool
}

// Obligation is one program point. Proof covers every slice length and may
// weaken what is known, so only its lack of a solution means anything. Each
// instance fixes one length and weakens nothing, so its solution is a real
// counterexample. In an Abstract one the state is any that the invariants of a
// loop allow, which an execution need not reach.
type Obligation struct {
	Position  token.Position
	Reason    string
	Callee    string
	Abstract  bool
	Proof     Query
	Instances []Query
	// Terms, when set, replaces Proof, which is then empty and says nothing.
	Terms *TermQuery
	// Refute is 0, or the number, from 1, of the entry of Refutes that this point
	// belongs to. Such a point is expected to fail somewhere.
	Refute int
}

// RefuteSite is one refute statement. It succeeds if at least one of its points
// has a counterexample. If all of them hold, or it has none because no path
// reaches it, it fails with Reason.
type RefuteSite struct {
	Position token.Position
	Reason   string
}

// SliceVerification lists the points of a function in the order they are met.
// Entry states what requires says, for the same lengths as the instances.
// Possible means that at every call, from any state that reaches it, all the
// callee promises could be kept. No false promise then hides a caller's fault.
type SliceVerification struct {
	Entry       []Query
	Obligations []Obligation
	Possible    bool
}

// LoopVerification lists the points of a function over int and bool, path by
// path, in the order Gobra's backend meets them. Each Proof query is exact: its
// solution is a counterexample. Entry states what requires says.
type LoopVerification struct {
	Entry      Query
	EntryTerms *TermQuery // when set, replaces Entry
	// Refutes lists every refute statement of the function, also one that no
	// path reaches.
	Refutes     []RefuteSite
	Obligations []Obligation
}

type Goal struct {
	Condition *Expr
	Reason    string
	Position  token.Position
	// ModelBoundary checks whether finite terms represent the values of
	// logical expressions. A failure is not a source-level counterexample.
	ModelBoundary bool
	// Abstract goals depend on a loop's havocked head state (Function.Inputs
	// whose names contain '#'). A falsifying model may be an unreachable
	// state admitted by a weak invariant, not a source-level execution.
	Abstract bool
	// LoopHeadCut marks a goal recorded in the body or post statement of a
	// raw checked loop, i.e. one of the overflow Asserts the pinned Gobra
	// OverflowChecksTransform generates inside its While, checked for an
	// arbitrary head under the mathematical guard. It is stamped where the
	// goal is created, never inferred from terms the loop's exit path also
	// mentions. Its refutation is a replayed Gobra loop-head obligation: the
	// head value is reported in AbstractModel, never as a source parameter,
	// because Go wraps the guard and leaves the loop before the body runs.
	// Abstract is also set.
	LoopHeadCut bool
	// SearchExitCut marks an assertion over a replayable abstract array loop exit.
	SearchExitCut bool
	Callee        string // Set for a call-site requires goal.
}

// Inputs lists the parameters, then any fresh loop-head values; the latter
// are named "<variable>#<n>", which no Go identifier can collide with.
type Function struct {
	Name     string
	Imported bool // of a package that the verified one imports
	// Needed marks an imported function that has to be proved for the verdict, also
	// if nothing calls it: Gobra checks the contracts and the pure functions of
	// imported packages too.
	Needed bool
	// ContractOnly says that nothing calls this imported function, and that only its
	// contract was checked. A proof of it is none of its body.
	ContractOnly bool
	Position     token.Position
	End          token.Position // just after the body; only the jump executor sets it
	Inputs       []*Expr
	Assumptions  []*Expr
	Goals        []Goal
	// Cases, when set, split the function exhaustively, here by how its
	// pointers alias. They replace Assumptions and Goals. Every case has the
	// same obligations at the same index.
	Cases []Case
	// Slices, when set, replaces Assumptions and Goals.
	Slices *SliceVerification
	// Loops, when set, replaces Assumptions and Goals.
	Loops  *LoopVerification
	Heap   *HeapLayout
	Opaque *OpaqueVerification
	// Each closed universal requires is validated exactly before checking the body.
	EntryUniversals []Function
	// Array initializer VCs have independent cut assumptions in their terms.
	IndependentLinearGoals bool

	Dependencies []string // All direct callees whose bodies must be proved first.
	// Outside lists, for the package lane, the functions a package has that
	// the lane cannot lower: a statement of each is outside the fragment.
	Outside []OutsideFunction
	// PackageCalls marks a function of the package lane: its own obligations
	// are checked before its callees, so that a call precondition that fails
	// refutes the caller even when the callee is itself refuted.
	PackageCalls bool
	// CycleRule allows the function in a cycle of calls. Whoever sets it states
	// that the function is not pure; that each of its obligations uses no more
	// of a callee than its contract; and that, if it promises to end, the measure
	// is checked at every call. The prover then decides the cycle as a whole.
	CycleRule          bool
	CallResults        []*Expr // Fresh unconstrained variables; ensures are guard-local.
	RawPureBoolean     bool    // Validated side-effect-free raw Boolean return.
	HasDeferredCalls   bool    // Deferred callees are independently checked before reporting outcomes.
	HasInlinePureCalls bool    // No modular summary is used if CallResults is empty.

	// HasModularMethods: some method call was checked against declared
	// clauses only. Its caller goals never contain callee body terms.
	HasModularMethods bool
	// HasModularRecordCalls: the same for record permission calls. Whatever
	// fails in such a caller fails under its callees' contracts alone.
	HasModularRecordCalls bool

	// WithoutEnsures is the same caller lowered without assuming any callee
	// postcondition. A refuted callee's promise may be false, so only
	// obligations that also hold here are independent of it.
	WithoutEnsures *Function

	ExactCallContracts bool // Requires exact evaluation of instantiated clauses.
	// HasCheckedLoopCut: some goal's path assumes a raw checked loop's
	// mathematical guard (CutGuard). The finite bit-vector backend wraps that
	// arithmetic and would prove the guarded body goals vacuously, so the
	// function must be checked by the exact backend, which alone can refute
	// them. A cut failure there is a Gobra loop-head obligation, never a Go
	// execution witness: report it with AbstractModelKind gobra-checked-loop-head.
	HasCheckedLoopCut bool
	Mathematical      bool // Unchecked Gobra int as Viper Int; exact backend only, no Go overflow guarantee.
}

type Program struct {
	Package   string
	Files     []string
	Functions []Function
	// Imports are the packages the verified package imported; only the
	// package lane sets it.
	Imports []PackageImport
	// Outside lists, for the package lane, the functions of the verified package
	// and of its imports that the lane cannot lower. They are never proved; a
	// function that calls one is outside the fragment as well.
	Outside []OutsideFunction
	// NoFunction says that the verified package declares no function, that every
	// member it does declare was checked, and that nothing of it or of its
	// imports was refused. Without it a package with nothing to prove is
	// undecided. A member that needs a proof, such as the body of a predicate, is
	// in Functions and not only in Members.
	NoFunction bool
	// Members lists what was checked besides functions, by its types alone.
	Members []PackageMember
}

// PackageMember is a checked member of the verified package that needs no proof.
type PackageMember struct {
	Kind     string // "type", "const", "import", ...
	Name     string
	Position token.Position
}

// OutsideFunction is a function the package lane cannot lower, with the
// reason. It is never proved; a call to it leaves its caller undecided.
type OutsideFunction struct {
	Name     string // PACKAGE.NAME
	Imported bool   // of a package that the verified one imports
	Needed   bool   // as for a Function
	Package  string
	File     string
	Position token.Position
	Reason   string
}

// Load selects ordinary host Go files under the running toolchain's default
// build context, with no user build tags. Use LoadFiles for an already selected
// source snapshot (including a build with custom tags).
func Load(dir string) (*Program, error) {
	ctx := build.Default
	ctx.BuildTags = nil
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	files := make(map[string][]byte)
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		match, err := ctx.MatchFile(dir, name)
		if err != nil {
			return nil, err
		}
		if match {
			files[name], err = os.ReadFile(filepath.Join(dir, name))
			if err != nil {
				return nil, err
			}
		}
	}
	return LoadFilesForArch(files, ctx.GOARCH)
}

// LoadFiles consumes the given exact (already build-selected) basename-to-bytes
// snapshot for the host architecture. It never reloads project source from disk.
func LoadFiles(files map[string][]byte) (*Program, error) {
	return LoadFilesForArch(files, runtime.GOARCH)
}

// LoadFilesForArch is LoadFiles for an explicit architecture. Both 32-bit and 64-bit
// target int widths are supported; Go type checking and contract checking must agree
// on the sizes of architecture-dependent integer constants and expressions.
func LoadFilesForArch(files map[string][]byte, arch string) (*Program, error) {
	return LoadFilesForVersion(files, arch, "")
}

// LoadFilesForVersion additionally sets the module's Go language version
// as reported by go list (without the "go" prefix). An empty version uses
// the toolchain's default rules; build constraints still apply per file.
func LoadFilesForVersion(files map[string][]byte, arch, modVersion string) (*Program, error) {
	lang := ""
	if modVersion != "" {
		lang = version.Lang("go" + modVersion)
		if lang == "" {
			return nil, fmt.Errorf("native front: invalid Go version %q", modVersion)
		}
	}

	if len(files) == 0 {
		return nil, fmt.Errorf("native front: no selected Go files")
	}
	sizes := types.SizesFor("gc", arch)
	if sizes == nil {
		return nil, fmt.Errorf("native front: unsupported architecture %q", arch)
	}
	width := 8 * int(sizes.Sizeof(types.Typ[types.Int]))
	if width != 32 && width != 64 {
		return nil, fmt.Errorf("native front: unsupported int width %d", width)
	}
	fnames := make([]string, 0, len(files))
	for name := range files {
		if filepath.Base(name) != name || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") {
			return nil, fmt.Errorf("native front: invalid selected filename %q", name)
		}
		fnames = append(fnames, name)
	}
	sort.Strings(fnames)
	fset := token.NewFileSet()
	asts := make([]*ast.File, 0, len(fnames))
	for _, name := range fnames {
		file, err := parser.ParseFile(fset, name, files[name], parser.ParseComments|parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		if err := validateFile(fset, file, files[name]); err != nil {
			return nil, err
		}
		if arch != runtime.GOARCH && len(file.Imports) != 0 {
			return nil, fmt.Errorf("native front: imports are unsupported for cross-architecture snapshots")
		}
		asts = append(asts, file)
	}
	info := typeInfo()
	cfg := types.Config{GoVersion: lang, Sizes: sizes, Importer: importer.ForCompiler(fset, "gc", lookupPublicStd)}
	pkg, err := cfg.Check("nativefront/"+asts[0].Name.Name, fset, asts, info)
	if err != nil {
		return nil, err
	}
	calls := newCallCatalog(fset, pkg)
	for _, file := range asts {
		for _, decl := range file.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && !heap.Applicable(fn) {
				calls.add(info, fn, nil)
			}
		}
	}
	p := &Program{Package: pkg.Name(), Files: fnames}
	for i, file := range asts {
		memory := make(map[*ast.FuncDecl]Function)
		for _, decl := range file.Decls {
			if d, ok := decl.(*ast.FuncDecl); ok && heap.Applicable(d) {
				f, err := heap.LowerForWidth(fset, pkg, file, d, width)
				if err != nil {
					return nil, err
				}
				memory[d] = translateHeap(f)
			}
		}
		asserts, err := attachAssertions(fset, pkg, file, files[fnames[i]])
		if err != nil {
			return nil, err
		}
		loops, err := attachLoopSpecs(fset, pkg, file, files[fnames[i]])
		if err != nil {
			return nil, err
		}
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				if err := validateDecl(fset, info, d); err != nil {
					return nil, err
				}
			case *ast.FuncDecl:
				if f, ok := memory[d]; ok {
					p.Functions = append(p.Functions, f)
					continue
				}
				f, err := lowerFunction(calls, info, d, asserts, loops, width)
				if err != nil {
					return nil, err
				}
				p.Functions = append(p.Functions, f)
			}
		}
	}
	if len(p.Functions) == 0 {
		return nil, fmt.Errorf("native front: no functions with checked contracts")
	}
	if err := p.validateCallDAG(); err != nil {
		return nil, err
	}
	return p, nil
}

func typeInfo() *types.Info {
	return &types.Info{Types: make(map[ast.Expr]types.TypeAndValue), Uses: make(map[*ast.Ident]types.Object), Defs: make(map[*ast.Ident]types.Object)}
}

func unsupported(p token.Position, format string, args ...any) error {
	return fmt.Errorf("%s: native front: %s", p, fmt.Sprintf(format, args...))
}

// Use actual Go export data, never a hand-modeled time package. Only scalar
// constants and explicit type conversions can be used by the lowerer.
func lookupPublicStd(path string) (io.ReadCloser, error) {
	if path != "time" {
		return nil, fmt.Errorf("unsupported import %q", path)
	}
	// Running in GOROOT, with an explicit local toolchain and no module or
	// user flags, keeps export lookup independent of the input snapshot.
	cmd := exec.Command(filepath.Join(runtime.GOROOT(), "bin", "go"), "list", "-p=1", "-export", "-f", "{{.Export}}", "time")
	cmd.Dir = runtime.GOROOT()
	cmd.Env = append(os.Environ(), "GOENV=off", "GOFLAGS=", "GOWORK=off", "GO111MODULE=off", "GOTOOLCHAIN=local", "GOOS="+runtime.GOOS, "GOARCH="+runtime.GOARCH, "CGO_ENABLED=0")
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("load Go time export data: %w", err)
	}
	return os.Open(strings.TrimSpace(string(out)))
}

func validateFile(fset *token.FileSet, file *ast.File, src []byte) error {
	attached := make(map[*ast.CommentGroup]bool)
	for _, decl := range file.Decls {
		if d, ok := decl.(*ast.FuncDecl); ok && d.Doc != nil {
			attached[d.Doc] = true
		}
	}
	for _, group := range file.Comments {
		for _, c := range group.List {
			pos := fset.PositionFor(c.Pos(), false)
			text := c.Text
			if strings.HasPrefix(text, "//line ") || strings.HasPrefix(text, "/*line ") ||
				(strings.HasPrefix(text, "//go:") && !strings.HasPrefix(text, "//go:build ")) {
				return unsupported(pos, "unsupported Go directive %q", text)
			}
			if strings.HasPrefix(text, "/*") && strings.Contains(text, "@") {
				return unsupported(pos, "block annotations are not supported")
			}
			if spec, isSpec := specText(text); isSpec {
				// Gobrafier removes // with zero or one ASCII whitespace
				// before @. Do not prove annotations it would leave as comments.
				marker := text[2:]
				at := strings.IndexByte(marker, '@')
				if at != 0 && (at != 1 || !strings.ContainsRune(" \t\v\f", rune(marker[0]))) {
					return unsupported(pos, "unsupported annotation marker")
				}
				// Go's scanner strips embedded CRs from comment text. Gobra
				// processes the raw file and treats CR as a line break.
				raw, _, _ := bytes.Cut(src[pos.Offset:], []byte{'\n'})
				badSpace := strings.ContainsFunc(marker[at+1:], func(r rune) bool {
					return unicode.IsSpace(r) && r != ' ' && r != '\t'
				})
				if badSpace || string(bytes.TrimSuffix(raw, []byte{'\r'})) != text {
					return unsupported(pos, "unsupported whitespace in annotation")
				}
				// Loop annotation placement is checked by attachLoopSpecs.
				if cmd, _ := splitClause(spec); cmd != "assert" && cmd != "invariant" && cmd != "decreases" && !attached[group] {
					return unsupported(pos, "annotation outside a function contract")
				}
			}
		}
	}
	var reserved *ast.Ident
	ast.Inspect(file, func(n ast.Node) bool {
		if reserved != nil {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && (id.Name == "old" || id.Name == "assert" || id.Name == "invariant" || id.Name == "decreases") {
			reserved = id
		}
		return true
	})
	if reserved != nil {
		return unsupported(fset.PositionFor(reserved.Pos(), false), "reserved Gobra keyword %q", reserved.Name)
	}
	for _, im := range file.Imports {
		path, _ := strconv.Unquote(im.Path.Value)
		if path != "time" || (im.Name != nil && (im.Name.Name == "." || im.Name.Name == "_")) {
			return unsupported(fset.PositionFor(im.Pos(), false), "unsupported import %s", im.Path.Value)
		}
	}
	return nil
}

func validateDecl(fset *token.FileSet, info *types.Info, decl *ast.GenDecl) error {
	pos := fset.PositionFor(decl.Pos(), false)
	switch decl.Tok {
	case token.IMPORT:
		return nil
	case token.TYPE:
		for _, spec := range decl.Specs {
			ts := spec.(*ast.TypeSpec)
			if ts.TypeParams != nil {
				return unsupported(pos, "generic types are not supported")
			}
			if _, ok := scalar(info.Defs[ts.Name].Type()); !ok {
				return unsupported(pos, "non-scalar type %q", ts.Name.Name)
			}
		}
	case token.CONST:
		for _, spec := range decl.Specs {
			vs := spec.(*ast.ValueSpec)
			for _, name := range vs.Names {
				if _, ok := scalar(info.Defs[name].Type()); !ok {
					return unsupported(pos, "non-scalar constant %q", name.Name)
				}
			}
			for _, ex := range vs.Values {
				if err := validateConst(info, ex); err != nil {
					return unsupported(fset.PositionFor(ex.Pos(), false), "%v", err)
				}
			}
		}
	default:
		return unsupported(pos, "unsupported package declaration %s", decl.Tok)
	}
	return nil
}
