package front

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/darrenoakey/goproof/internal/guard"
)

// This lane admits straight-line fixed int array *values*, nested to any
// depth: a fresh local bound to a literal or zero value, a constant-index
// store or read, by-value copies, and calls to functions in the same file.
// Variables marked `@` and parameters named by a leading `share` are shared:
// their cells have locations, so `acc(&a[i])` is meaningful for them. It is
// selected by source shape only; anything else is refused.
func rawArrayLocalStart(ts []rawToken) bool {
	arrays := arrayNames(ts)
	for i, t := range ts {
		switch {
		case t.tok == token.ILLEGAL, t.tok == token.IDENT && gobraReservedWord(t.lit):
			return false
		case t.tok == token.VAR:
			return true
		case t.tok == token.ASSIGN && i > 0 && ts[i-1].tok == token.RBRACK:
			return true // a cell store writes a by-value array this lane owns
		case t.tok == token.ASSIGN, t.tok == token.DEFINE:
			// Only a whole-array value claims the lane. A scalar assignment
			// (`r = 0`) or a cell read (`n := a[i]`) belongs to the
			// mathematical array lane, as does a contract clause alone.
			if wholeArrayValue(ts, i+1, arrays) {
				return true
			}
		}
	}
	return false
}

// arrayTypeAt reports whether `[N]int` starts at ts[i].
func arrayTypeAt(ts []rawToken, i int) bool {
	return i+3 < len(ts) && ts[i].tok == token.LBRACK && ts[i+1].tok == token.INT && ts[i+2].tok == token.RBRACK && ts[i+3].tok == token.IDENT && ts[i+3].lit == "int"
}

// arrayNames collects the names a source declares with a fixed array type
// (`a [2]int`, `a, b [2]int`). Locals bound by `:=` need no entry: binding a
// whole array already claims the lane.
func arrayNames(ts []rawToken) map[string]bool {
	names := make(map[string]bool)
	for i := range ts {
		if !arrayTypeAt(ts, i) {
			continue
		}
		for j := i - 1; j >= 0 && ts[j].tok == token.IDENT; j -= 2 {
			names[ts[j].lit] = true
			if j == 0 || ts[j-1].tok != token.COMMA {
				break
			}
		}
	}
	return names
}

// wholeArrayValue reports whether the expression at ts[i] is an array value,
// an `[N]int{...}` literal or a declared array name, and not a cell of one.
func wholeArrayValue(ts []rawToken, i int, arrays map[string]bool) bool {
	if i >= len(ts) {
		return false
	}
	end := i
	if arrayTypeAt(ts, i) {
		end = i + 4
		for depth := 0; end < len(ts); end++ {
			if ts[end].tok == token.LBRACE {
				depth++
			} else if ts[end].tok == token.RBRACE {
				depth--
			}
			if depth == 0 {
				break
			}
		}
	} else if ts[i].tok != token.IDENT || !arrays[ts[i].lit] {
		return false
	}
	return end+1 >= len(ts) || ts[end+1].tok != token.LBRACK
}

const maxLocalArray = 1024

// gobraReservedWord lists annotation-level keywords that belong to other
// native lanes; their presence means this lane must not claim the file.
func gobraReservedWord(s string) bool {
	switch s {
	case "share", "acc", "seq", "ghost", "invariant", "forall", "exists", "pure", "decreases", "old", "assert":
		return true
	}
	return false
}

type localAnnotation struct {
	kind string
	arg  string
	pos  token.Position
	at   token.Position // first byte of arg, on the same line as pos
}

// localSharing records the sharing syntax removed from the Go text. Lowering
// deletes each entry as it applies it; a leftover entry is an error.
type localSharing struct {
	marked map[int]token.Position // `x@`, by the offset of x
	params map[int][]rawToken     // `share x, y`, by the offset of the body's `{`
}

// rawSharingStart selects files with shared variables. `@` has a meaning only
// in this lane, so no other may see it. `share` is also read by the array
// initializer lane, which keeps the files it already claims.
func rawSharingStart(ts []rawToken) bool {
	if slices.ContainsFunc(ts, rawSharedMark) {
		return true
	}
	return hasRawArrayType(ts) && !arrayInitializerStart(ts) && !rawArraySearchStart(ts) &&
		slices.ContainsFunc(ts, func(t rawToken) bool { return t.tok == token.IDENT && t.lit == "share" })
}

func rawSharedMark(t rawToken) bool { return t.tok == token.ILLEGAL && t.lit == "@" }

func blank(body []byte, t rawToken) {
	for k := range t.lit {
		body[t.pos.Offset+k] = ' '
	}
}

// read removes the sharing syntax at ts[i] and returns the last token used.
// Lowering checks that each entry names a declaration that may be shared.
func (h localSharing) read(body []byte, ts []rawToken, i int) (int, error) {
	if rawSharedMark(ts[i]) {
		if i == 0 || ts[i-1].tok != token.IDENT {
			return i, unsupported(ts[i].pos, "@ must follow a declared name")
		}
		h.marked[ts[i-1].pos.Offset] = ts[i].pos
		blank(body, ts[i])
		return i, nil
	}
	if i == 0 || ts[i-1].tok != token.LBRACE {
		return i, unsupported(ts[i].pos, "share must be the first statement of a function body")
	}
	brace := ts[i-1].pos.Offset
	blank(body, ts[i])
	for {
		if ts[i+1].tok != token.IDENT {
			return i, unsupported(ts[i+1].pos, "share needs parameter names")
		}
		h.params[brace] = append(h.params[brace], ts[i+1])
		blank(body, ts[i+1])
		i += 2
		switch {
		case ts[i].tok == token.COMMA:
			body[ts[i].pos.Offset] = ' '
		case ts[i].tok == token.SEMICOLON:
			if ts[i].lit == ";" {
				blank(body, ts[i])
			}
			return i, nil
		default:
			return i, unsupported(ts[i].pos, "share must end in a statement separator")
		}
	}
}

// rawArrayLocalReads lifts `requires`/`ensures`/`assert` clauses and sharing
// syntax out of the Go text, preserving their source offsets. It is a text rewrite of the
// in-memory snapshot only; the original file is never touched.
func rawArrayLocalReads(src []byte, ts []rawToken) ([]byte, []localAnnotation, localSharing, error) {
	body := bytes.Clone(src)
	var out []localAnnotation
	sharing := localSharing{marked: map[int]token.Position{}, params: map[int][]rawToken{}}
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if rawSharedMark(t) || t.tok == token.IDENT && t.lit == "share" {
			last, err := sharing.read(body, ts, i)
			if err != nil {
				return nil, nil, sharing, err
			}
			i = last
			continue
		}
		if t.tok != token.IDENT || (t.lit != "requires" && t.lit != "ensures" && t.lit != "assert") {
			switch t.tok {
			case token.LBRACE:
				depth++
			case token.RBRACE:
				depth--
			}
			continue
		}
		isAssert := t.lit == "assert"
		if (isAssert && depth < 1) || (!isAssert && (depth != 0 || i == 0 || ts[i-1].tok != token.SEMICOLON)) {
			return nil, nil, sharing, unsupported(t.pos, "misplaced %s clause", t.lit)
		}
		start := t.pos.Offset + len(t.lit)
		end := start
		j := i + 1
		// A brace opened inside the clause belongs to an array literal.
		for braces := 0; ts[j].tok != token.SEMICOLON && (ts[j].tok != token.RBRACE || braces > 0) && ts[j].tok != token.EOF; j++ {
			x := ts[j]
			switch x.tok {
			case token.LBRACE:
				braces++
			case token.RBRACE:
				braces--
			}
			if x.pos.Line != t.pos.Line || x.tok == token.ILLEGAL {
				return nil, nil, sharing, unsupported(x.pos, "unsupported token in raw %s clause", t.lit)
			}
			end = x.pos.Offset + len(x.tok.String())
			if x.tok == token.IDENT || x.tok == token.INT {
				end = x.pos.Offset + len(x.lit)
			}
		}
		if end == start {
			return nil, nil, sharing, unsupported(t.pos, "%s requires an expression", t.lit)
		}
		if !isAssert && ts[j].tok != token.SEMICOLON {
			return nil, nil, sharing, unsupported(t.pos, "raw contract must end in a statement separator")
		}
		text := string(src[start:end])
		at := t.pos
		at.Offset = end - len(strings.TrimLeft(text, " \t"))
		at.Column += at.Offset - t.pos.Offset
		out = append(out, localAnnotation{kind: t.lit, arg: strings.TrimSpace(text), pos: t.pos, at: at})
		for k := t.pos.Offset; k < end; k++ {
			body[k] = ' '
		}
		if isAssert {
			body[t.pos.Offset] = '0'
		} else if ts[j].lit == ";" {
			body[ts[j].pos.Offset] = ' '
		}
		i = j - 1
		continue
	}
	return body, out, sharing, nil
}

func loadRawArrayLocals(name string, src []byte, ts []rawToken, opts RawOptions, width int, arch string) (*Program, error) {
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(ts[0].pos, "raw array locals require default mathematical mode")
	}
	body, annotations, sharing, err := rawArrayLocalReads(src, ts)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	if len(file.Decls) == 0 || len(file.Decls) > 32 {
		return nil, unsupported(pos(file.Pos()), "array local function count outside admitted range")
	}
	for _, d := range file.Decls {
		if _, ok := d.(*ast.FuncDecl); !ok {
			return nil, unsupported(pos(d.Pos()), "only function declarations are supported with array locals")
		}
	}
	// Go must not report "declared and not used" for a local that is read
	// only by an assertion. Mark exactly those reads, then restore.
	type saved struct {
		block *ast.BlockStmt
		list  []ast.Stmt
	}
	snapshot := func(l []ast.Stmt) []ast.Stmt { return append([]ast.Stmt(nil), l...) }
	var restore []saved
	undo := func() {
		// Newest first: each snapshot of a block includes the earlier edits.
		for _, r := range slices.Backward(restore) {
			r.block.List = r.list
		}
	}
	assertionAt := map[int]localAnnotation{}
	for _, q := range annotations {
		if q.kind == "assert" {
			assertionAt[q.pos.Offset] = q
		}
	}
	ast.Inspect(file, func(n ast.Node) bool {
		if fn, ok := n.(*ast.FuncDecl); ok && fn.Body != nil && fn.Type.Results != nil {
			// Gobra allows a bare `return` for named results; Go requires
			// the names. Rewrite for type-checking only, then restore.
			for i, st := range fn.Body.List {
				if r, ok := st.(*ast.ReturnStmt); ok && len(r.Results) == 0 {
					restore = append(restore, saved{fn.Body, snapshot(fn.Body.List)})
					results := make([]ast.Expr, fn.Type.Results.NumFields())
					for k, f := range fn.Type.Results.List {
						for _, nm := range f.Names {
							results[k] = &ast.Ident{Name: nm.Name, NamePos: r.Pos()}
						}
					}
					fn.Body.List = append([]ast.Stmt{}, fn.Body.List...)
					fn.Body.List[i] = &ast.ReturnStmt{Return: r.Pos(), Results: results}
				}
			}
			// A named-result body that falls off its end needs a final
			// return for Go; Gobra treats it as the implicit return.
			if len(fn.Body.List) == 0 || !endsWithReturn(fn.Body.List[len(fn.Body.List)-1]) {
				results := make([]ast.Expr, fn.Type.Results.NumFields())
				for k, f := range fn.Type.Results.List {
					for _, nm := range f.Names {
						results[k] = &ast.Ident{Name: nm.Name, NamePos: fn.Body.Rbrace}
					}
				}
				restore = append(restore, saved{fn.Body, snapshot(fn.Body.List)})
				fn.Body.List = append(fn.Body.List, &ast.ReturnStmt{Return: fn.Body.Rbrace, Results: results})
			}
		}
		blk, ok := n.(*ast.BlockStmt)
		if !ok {
			return true
		}
		for i, st := range blk.List {
			ex, ok := st.(*ast.ExprStmt)
			if !ok {
				continue
			}
			lit, ok := ex.X.(*ast.BasicLit)
			at := pos(ex.Pos())
			q, marked := assertionAt[at.Offset]
			if !ok || !marked || lit.Value != "0" {
				continue
			}
			names := assertionNames(q.arg)
			if len(names) == 0 {
				continue
			}
			restore = append(restore, saved{blk, snapshot(blk.List)})
			lhs := make([]ast.Expr, len(names))
			rhs := make([]ast.Expr, len(names))
			for k, nm := range names {
				lhs[k] = &ast.Ident{Name: "_", NamePos: st.Pos()}
				rhs[k] = &ast.Ident{Name: nm, NamePos: st.Pos()}
			}
			blk.List[i] = &ast.AssignStmt{Lhs: lhs, Tok: token.ASSIGN, TokPos: st.Pos(), Rhs: rhs}
		}
		return true
	})
	info := typeInfo()
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	_, err = cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	undo()
	if err != nil {
		return nil, err
	}
	contracts, err := clausesByFunction(file, annotations, pos)
	if err != nil {
		return nil, err
	}
	decls := make(map[types.Object][]localAnnotation, len(contracts))
	for fn, own := range contracts {
		decls[info.Defs[fn.Name]] = own
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	issues := &localTypeErrors{}
	for _, d := range file.Decls {
		fn := d.(*ast.FuncDecl)
		f, err := lowerArrayLocalFunction(fn, assertionAt, sharing, issues, info, fset, width, decls)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	for _, q := range assertionAt {
		return nil, unsupported(q.pos, "assertion is not a statement in a supported function")
	}
	for _, at := range sharing.marked {
		return nil, unsupported(at, "@ does not mark a supported variable declaration")
	}
	for _, names := range sharing.params {
		return nil, unsupported(names[0].pos, "share must be the first statement of a function body")
	}
	if len(p.Functions) == 0 {
		return nil, unsupported(pos(file.Pos()), "no functions to verify")
	}
	// The whole file is inside the supported subset, so these are source type
	// errors and not gaps. A program that has any is never handed to a prover.
	if len(*issues) != 0 {
		return nil, &RawTypeErrors{issues: *issues}
	}
	return p, nil
}

// clausesByFunction gives each declaration only the clauses written directly
// before it. A clause that belongs to no declaration is an error, never a
// silently dropped or borrowed obligation.
func clausesByFunction(file *ast.File, all []localAnnotation, pos func(token.Pos) token.Position) (map[*ast.FuncDecl][]localAnnotation, error) {
	out := make(map[*ast.FuncDecl][]localAnnotation, len(file.Decls))
	next := 0
	for _, d := range file.Decls {
		fn := d.(*ast.FuncDecl)
		start, end := pos(fn.Pos()).Offset, pos(fn.End()).Offset
		var own []localAnnotation
		for ; next < len(all) && all[next].pos.Offset < end; next++ {
			q := all[next]
			if q.kind == "assert" {
				continue // checked where it stands in the body, never a contract
			}
			if q.pos.Offset >= start {
				return nil, unsupported(q.pos, "%s clause inside a declaration", q.kind)
			}
			own = append(own, q)
		}
		out[fn] = own
	}
	if next < len(all) {
		return nil, unsupported(all[next].pos, "%s clause has no function declaration", all[next].kind)
	}
	return out, nil
}

// assertionNames lists the Go identifiers an assertion reads, so Go's
// unused-local check sees the same reads the verifier will check.
func assertionNames(arg string) []string {
	x, err := parser.ParseExpr(arg)
	if err != nil {
		return nil
	}
	var out []string
	ast.Inspect(x, func(n ast.Node) bool {
		if _, ok := n.(*ast.ArrayType); ok {
			return false
		}
		if id, ok := n.(*ast.Ident); ok && !gobraReservedWord(id.Name) && id.Name != "len" && id.Name != "cap" {
			out = append(out, id.Name)
		}
		return true
	})
	return out
}

// stableLocalName rejects names that would shadow something a clause means.
func stableLocalName(name string) bool {
	return validQuantName(name) && name != "len" && name != "cap"
}

func lowerArrayLocalFunction(fn *ast.FuncDecl, assertions map[int]localAnnotation, sharing localSharing, issues *localTypeErrors, info *types.Info, fset *token.FileSet, width int, decls map[types.Object][]localAnnotation) (Function, error) {
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	fail := func(p token.Pos, format string, a ...any) (Function, error) {
		return Function{}, unsupported(pos(p), format, a...)
	}
	if fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || fn.Name.Name != "main" && !stableLocalName(fn.Name.Name) {
		return fail(fn.Pos(), "array locals require an ordinary body-bearing function")
	}
	sig, ok := info.Defs[fn.Name].Type().(*types.Signature)
	if !ok || sig.Variadic() {
		return fail(fn.Pos(), "variadic functions are unsupported")
	}
	f := Function{Name: fn.Name.Name, Position: pos(fn.Pos()), Mathematical: true}
	st := &arrayLocalState{f: &f, fset: fset, info: info, values: map[types.Object]localValue{}, sig: sig, assumed: truth(true), width: width, decls: decls, shared: map[types.Object]bool{}, sharing: sharing, issues: issues}
	for i := 0; i < sig.Params().Len(); i++ {
		v := sig.Params().At(i)
		if !stableLocalName(v.Name()) {
			return fail(v.Pos(), "parameters need stable names")
		}
		x, err := st.freshInput(v)
		if err != nil {
			return Function{}, err
		}
		st.values[v] = x
	}
	for i := 0; i < sig.Results().Len(); i++ {
		v := sig.Results().At(i)
		if !stableLocalName(v.Name()) {
			return fail(v.Pos(), "array results need stable names")
		}
		x, err := st.zero(v)
		if err != nil {
			return Function{}, err
		}
		st.values[v] = x
	}
	// Contracts name the immutable input parameters and the results, which are
	// exclusive even when the body shares its local copies of them. A store to
	// a parameter is invisible to `ensures`.
	entry := localNames{}
	for i := 0; i < sig.Params().Len(); i++ {
		entry[sig.Params().At(i).Name()] = st.values[sig.Params().At(i)]
	}
	var ensures []localAnnotation
	for _, q := range decls[info.Defs[fn.Name]] {
		if q.kind == "ensures" {
			ensures = append(ensures, q)
			continue
		}
		y, err := st.pure(q, entry)
		if err != nil {
			return Function{}, err
		}
		f.Assumptions = append(f.Assumptions, y)
	}
	if err := st.shareParams(fn); err != nil {
		return Function{}, err
	}
	if err := st.stmts(fn.Body.List, assertions); err != nil {
		return Function{}, err
	}
	for i := 0; i < sig.Results().Len(); i++ {
		entry[sig.Results().At(i).Name()] = st.values[sig.Results().At(i)]
	}
	for _, q := range ensures {
		y, err := st.pure(q, entry)
		if err != nil {
			return Function{}, err
		}
		st.goal(y, "postcondition", q.pos, "")
	}
	if len(f.Goals) == 0 {
		return fail(fn.Pos(), "array local function has no verification conditions")
	}
	return f, nil
}

// localValue is an int or a fixed array of values, with its int cells laid
// out flat in index order. Cells are never mutated, so slices may be shared.
type localValue struct {
	typ   types.Type
	cells []*Expr
	loc   *localLoc // set only while the value denotes shared memory
}

// localLoc is the first cell of a location inside a shared variable.
type localLoc struct {
	root   types.Object
	offset int64
}

// copied is the value itself. Assignment, passing and returning all copy, so
// a stored value never carries the location it was read from.
func (v localValue) copied() localValue { return localValue{typ: v.typ, cells: v.cells} }

// localCells is the number of int cells in t, or 0 when t is unsupported.
func localCells(t types.Type) int64 {
	if t == types.Typ[types.Int] {
		return 1
	}
	a, ok := t.(*types.Array)
	if !ok || a.Len() < 1 || a.Len() > maxLocalArray {
		return 0
	}
	n := localCells(a.Elem()) * a.Len()
	if n > maxLocalArray {
		return 0
	}
	return n
}

// at selects element n of an array value.
func (v localValue) at(n int64) localValue {
	elem := v.typ.(*types.Array).Elem()
	size := localCells(elem)
	out := localValue{typ: elem, cells: v.cells[n*size : (n+1)*size]}
	if v.loc != nil {
		out.loc = &localLoc{v.loc.root, v.loc.offset + n*size}
	}
	return out
}

// arrayLocalState is the current by-value binding environment of one
// function. Bindings are replaced, never mutated.
type arrayLocalState struct {
	f       *Function
	fset    *token.FileSet
	info    *types.Info
	values  map[types.Object]localValue
	sig     *types.Signature
	width   int
	decls   map[types.Object][]localAnnotation
	assumed *Expr // callee postconditions established before this point
	shared  map[types.Object]bool
	sharing localSharing
	issues  *localTypeErrors
}

// localTypeErrors collects source type errors across a file. A contract is
// lowered again at every call, so each site is recorded once.
type localTypeErrors []RawTypeDiagnostic

func (e *localTypeErrors) add(at token.Position, format string, a ...any) {
	if !slices.ContainsFunc(*e, func(d RawTypeDiagnostic) bool { return d.Position == at }) {
		*e = append(*e, RawTypeDiagnostic{at, fmt.Sprintf(format, a...)})
	}
}

// shareParams applies a leading `share`. It affects only the body's copies.
func (s *arrayLocalState) shareParams(fn *ast.FuncDecl) error {
	brace := s.position(fn.Body.Lbrace).Offset
	names := s.sharing.params[brace]
	delete(s.sharing.params, brace)
	for _, name := range names {
		var v types.Object
		for _, tuple := range []*types.Tuple{s.sig.Params(), s.sig.Results()} {
			for i := 0; i < tuple.Len(); i++ {
				if tuple.At(i).Name() == name.lit {
					v = tuple.At(i)
				}
			}
		}
		if v == nil || s.shared[v] {
			return unsupported(name.pos, "share needs distinct parameters or results of this function, not %q", name.lit)
		}
		s.shared[v] = true
	}
	return nil
}

// declare makes a local shared if its declaration was marked `@`.
func (s *arrayLocalState) declare(id *ast.Ident, v types.Object) {
	at := s.position(id.Pos()).Offset
	if _, ok := s.sharing.marked[at]; ok {
		delete(s.sharing.marked, at)
		s.shared[v] = true
	}
}

// read is a variable's current value, with its location if it is shared.
func (s *arrayLocalState) read(v types.Object) (localValue, bool) {
	x, ok := s.values[v]
	if ok && s.shared[v] {
		x.loc = &localLoc{root: v}
	}
	return x, ok
}

// goal records an obligation under exactly the callee postconditions that
// precede it. They are not function-wide assumptions: a call's own `ensures`
// must never help discharge its `requires` or anything earlier.
func (s *arrayLocalState) goal(y *Expr, reason string, at token.Position, callee string) {
	s.f.Goals = append(s.f.Goals, Goal{Condition: implies(s.assumed, y), Reason: reason, Position: at, Callee: callee})
}

// localNames is what one clause may mention, by source name.
type localNames map[string]localValue

// localConjunct is one top-level `&&` operand of a clause: a pure Boolean, or
// the location whose full permission `acc` demands.
type localConjunct struct {
	pure   *Expr
	access *localValue
}

// conjuncts lowers a clause. `acc` is admitted only as a top-level conjunct;
// anywhere else the pure lowering refuses it.
func (s *arrayLocalState) conjuncts(q localAnnotation, names localNames) ([]localConjunct, error) {
	x, err := parser.ParseExpr(q.arg)
	if err != nil {
		return nil, unsupported(q.pos, "array contract syntax: %v", err)
	}
	var out []localConjunct
	var walk func(ast.Expr) error
	walk = func(e ast.Expr) error {
		e = ast.Unparen(e)
		if b, ok := e.(*ast.BinaryExpr); ok && b.Op == token.LAND {
			if err := walk(b.X); err != nil {
				return err
			}
			return walk(b.Y)
		}
		if call, ok := e.(*ast.CallExpr); ok {
			if id, ok := call.Fun.(*ast.Ident); ok && id.Name == "acc" {
				v, err := s.access(q, call, names)
				if v != nil {
					out = append(out, localConjunct{access: v})
				}
				return err
			}
		}
		y, err := lowerLocalClauseExpr(e, names, s.width)
		if err != nil {
			return unsupported(q.pos, "array contract: %v", err)
		}
		if y.Width != 0 {
			return unsupported(q.pos, "%s needs a Boolean expression", q.kind)
		}
		out = append(out, localConjunct{pure: y})
		return nil
	}
	return out, walk(x)
}

// access resolves `acc(&e)`. Taking the address of an exclusive e is a type
// error at e, as in Gobra; the result is then nil and the program is rejected.
func (s *arrayLocalState) access(q localAnnotation, call *ast.CallExpr, names localNames) (*localValue, error) {
	if len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return nil, unsupported(q.pos, "only full permission acc(&x) is supported")
	}
	ref, ok := ast.Unparen(call.Args[0]).(*ast.UnaryExpr)
	if !ok || ref.Op != token.AND {
		return nil, unsupported(q.pos, "acc needs the address of a variable or array element")
	}
	v, ok, err := lowerLocalClauseValue(ref.X, names, s.width)
	if err != nil {
		return nil, unsupported(q.pos, "array contract: %v", err)
	}
	if _, literal := ast.Unparen(ref.X).(*ast.CompositeLit); !ok || literal {
		return nil, unsupported(q.pos, "acc needs the address of a variable or array element")
	}
	if v.loc == nil {
		at := q.at
		at.Offset += int(ref.X.Pos()) - 1
		at.Column += int(ref.X.Pos()) - 1
		s.issues.add(at, "%s is not effective addressable", types.ExprString(ref.X))
		return nil, nil
	}
	return &v, nil
}

// pure lowers a contract clause. Contracts see only exclusive variables, so
// `acc` in one is a type error and never reaches the returned condition.
func (s *arrayLocalState) pure(q localAnnotation, names localNames) (*Expr, error) {
	parts, err := s.conjuncts(q, names)
	if err != nil {
		return nil, err
	}
	y := truth(true)
	for _, part := range parts {
		if part.pure == nil {
			return nil, unsupported(q.pos, "permissions in %s are unsupported", q.kind)
		}
		y = and(y, part.pure)
	}
	return y, nil
}

func (s *arrayLocalState) position(p token.Pos) token.Position { return s.fset.PositionFor(p, false) }

func (s *arrayLocalState) fail(p token.Pos, format string, a ...any) error {
	return unsupported(s.position(p), format, a...)
}

// zero is the initial value of a result or an uninitialized local.
func (s *arrayLocalState) zero(v types.Object) (localValue, error) {
	n := localCells(v.Type())
	if n == 0 {
		return localValue{}, s.fail(v.Pos(), "%s has unsupported type %s", v.Name(), v.Type())
	}
	xs := make([]*Expr, n)
	for i := range xs {
		xs[i] = initializerNumber(0)
	}
	return localValue{typ: v.Type(), cells: xs}, nil
}

// freshInput declares unconstrained cells for a parameter.
func (s *arrayLocalState) freshInput(v types.Object) (localValue, error) {
	n := localCells(v.Type())
	if n == 0 || n > maxRawArray {
		return localValue{}, s.fail(v.Pos(), "parameter %s has unsupported type %s", v.Name(), v.Type())
	}
	xs := make([]*Expr, n)
	for i := range xs {
		name := v.Name()
		if v.Type() != types.Typ[types.Int] {
			name += "#" + strconv.Itoa(i)
		}
		xs[i] = initializerVariable(name)
	}
	s.f.Inputs = append(s.f.Inputs, xs...)
	return localValue{typ: v.Type(), cells: xs}, nil
}

// value lowers an expression of type t to a copy of its value.
func (s *arrayLocalState) value(e ast.Expr, t types.Type) (localValue, error) {
	v, err := s.located(e, t)
	return v.copied(), err
}

// located lowers an int literal, a named value, a constant-index selection, an
// array literal, or a call, keeping the location of a shared operand.
func (s *arrayLocalState) located(e ast.Expr, t types.Type) (localValue, error) {
	var out localValue
	var err error
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok := s.read(s.info.Uses[x])
		if !ok {
			return out, s.fail(e.Pos(), "unsupported array value name %q", x.Name)
		}
		out = v
	case *ast.IndexExpr:
		out, err = s.selected(x)
	case *ast.CompositeLit:
		out, err = s.literal(x)
	case *ast.CallExpr:
		var ok bool
		if out, ok, err = s.call(x); err == nil && !ok {
			err = s.fail(e.Pos(), "call has no value")
		}
	default:
		n, ok := initializerIntLiteral(e)
		if !ok {
			return out, s.fail(e.Pos(), "unsupported array value expression %T", x)
		}
		out = localValue{typ: types.Typ[types.Int], cells: []*Expr{initializerNumber(n)}}
	}
	if err == nil && !types.Identical(out.typ, t) {
		err = s.fail(e.Pos(), "value of type %s where %s is needed", out.typ, t)
	}
	return out, err
}

func (s *arrayLocalState) literal(lit *ast.CompositeLit) (localValue, error) {
	t := s.info.TypeOf(lit)
	a, ok := t.(*types.Array)
	if !ok || localCells(t) == 0 {
		return localValue{}, s.fail(lit.Pos(), "unsupported literal type %s", t)
	}
	if int64(len(lit.Elts)) != a.Len() {
		return localValue{}, s.fail(lit.Pos(), "array literal must have exactly %d positional elements", a.Len())
	}
	out := localValue{typ: t}
	for _, el := range lit.Elts {
		if _, keyed := el.(*ast.KeyValueExpr); keyed {
			return localValue{}, s.fail(el.Pos(), "keyed array literal is unsupported")
		}
		v, err := s.value(el, a.Elem())
		if err != nil {
			return localValue{}, err
		}
		out.cells = append(out.cells, v.cells...)
	}
	return out, nil
}

// selected reads `x[k]` with a constant k and records a bounds obligation.
func (s *arrayLocalState) selected(idx *ast.IndexExpr) (localValue, error) {
	base, err := s.located(idx.X, s.info.TypeOf(idx.X))
	if err != nil {
		return localValue{}, err
	}
	n, err := s.index(idx, base.typ)
	if err != nil {
		return localValue{}, err
	}
	return base.at(n), nil
}

func (s *arrayLocalState) index(idx *ast.IndexExpr, base types.Type) (int64, error) {
	a, ok := base.(*types.Array)
	if !ok {
		return 0, s.fail(idx.Pos(), "indexed base must be an array")
	}
	n, ok := initializerIntLiteral(idx.Index)
	if !ok {
		return 0, s.fail(idx.Index.Pos(), "array local index must be an integer constant")
	}
	if n < 0 || n >= a.Len() {
		return 0, s.fail(idx.Index.Pos(), "constant index %d is outside [0:%d]", n, a.Len())
	}
	s.recordBounds(n, a.Len(), idx.Pos())
	return n, nil
}

func (s *arrayLocalState) recordBounds(n, length int64, at token.Pos) {
	index, limit := initializerNumber(n), initializerNumber(length)
	s.goal(and(boolean("ge", index, initializerNumber(0)), boolean("lt", index, limit)), "array index bounds", s.position(at), "")
}

// store performs `x[i][j] = v`: the whole binding is replaced by an updated
// by-value copy; no aliasing is possible because bindings are values.
func (s *arrayLocalState) store(target *ast.IndexExpr, rhs ast.Expr) error {
	var path []*ast.IndexExpr
	root := ast.Expr(target)
	for {
		idx, ok := ast.Unparen(root).(*ast.IndexExpr)
		if !ok {
			break
		}
		path = append(path, idx)
		root = idx.X
	}
	id, ok := ast.Unparen(root).(*ast.Ident)
	if !ok {
		return s.fail(target.Pos(), "assignment target must be a named array")
	}
	obj := s.info.Uses[id]
	old, ok := s.values[obj]
	if !ok {
		return s.fail(target.Pos(), "%q is not a bound array local", id.Name)
	}
	typ, offset := old.typ, int64(0)
	for _, idx := range slices.Backward(path) {
		n, err := s.index(idx, typ)
		if err != nil {
			return err
		}
		typ = typ.(*types.Array).Elem()
		offset += n * localCells(typ)
	}
	v, err := s.value(rhs, typ)
	if err != nil {
		return err
	}
	cells := slices.Clone(old.cells)
	copy(cells[offset:], v.cells)
	s.values[obj] = localValue{typ: old.typ, cells: cells}
	return nil
}

func (s *arrayLocalState) bind(v types.Object, rhs ast.Expr) error {
	x, err := s.value(rhs, v.Type())
	if err != nil {
		return err
	}
	s.values[v] = x
	return nil
}

func (s *arrayLocalState) stmts(list []ast.Stmt, assertions map[int]localAnnotation) error {
	for i, st := range list {
		switch x := st.(type) {
		case *ast.DeclStmt:
			d, ok := x.Decl.(*ast.GenDecl)
			if !ok || d.Tok != token.VAR || len(d.Specs) != 1 {
				return s.fail(st.Pos(), "only single local declarations are supported with array locals")
			}
			v := d.Specs[0].(*ast.ValueSpec)
			if len(v.Names) != 1 || len(v.Values) > 1 {
				return s.fail(st.Pos(), "array local declaration needs one name and at most one value")
			}
			obj, ok := s.info.Defs[v.Names[0]].(*types.Var)
			if !ok || !stableLocalName(v.Names[0].Name) {
				return s.fail(st.Pos(), "array local needs a stable name")
			}
			s.declare(v.Names[0], obj)
			if len(v.Values) == 1 {
				if err := s.bind(obj, v.Values[0]); err != nil {
					return err
				}
				continue
			}
			fresh, err := s.zero(obj)
			if err != nil {
				return err
			}
			s.values[obj] = fresh
		case *ast.AssignStmt:
			if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
				return s.fail(st.Pos(), "compound assignment is unsupported with array locals")
			}
			if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
				return s.fail(st.Pos(), "parallel assignment is unsupported with array locals")
			}
			if idx, ok := ast.Unparen(x.Lhs[0]).(*ast.IndexExpr); ok {
				if x.Tok != token.ASSIGN {
					return s.fail(st.Pos(), "indexed declaration is invalid")
				}
				if err := s.store(idx, x.Rhs[0]); err != nil {
					return err
				}
				continue
			}
			id := ast.Unparen(x.Lhs[0]).(*ast.Ident)
			obj := s.info.Uses[id]
			if x.Tok == token.DEFINE {
				obj = s.info.Defs[id]
			}
			v, ok := obj.(*types.Var)
			if !ok || !stableLocalName(id.Name) {
				return s.fail(st.Pos(), "assignment target is not a stable variable")
			}
			if x.Tok == token.DEFINE {
				s.declare(id, v)
			}
			if err := s.bind(v, x.Rhs[0]); err != nil {
				return err
			}
		case *ast.EmptyStmt, *ast.ExprStmt:
			// An assertion marker is a lone `0` expression statement. Any
			// other bare expression is not a supported statement here.
			at := s.position(st.Pos()).Offset
			if q, ok := assertions[at]; ok {
				delete(assertions, at)
				if err := s.assertion(q); err != nil {
					return err
				}
				continue
			}
			// Not a marker: a statement-level call to a local function.
			ex, isExpr := st.(*ast.ExprStmt)
			if !isExpr {
				return s.fail(st.Pos(), "empty statement is unsupported")
			}
			call, isCall := ast.Unparen(ex.X).(*ast.CallExpr)
			if !isCall {
				return s.fail(st.Pos(), "unsupported statement %T with array locals", st)
			}
			if _, _, err := s.call(call); err != nil {
				return err
			}
		case *ast.ReturnStmt:
			if len(x.Results) != 0 && len(x.Results) != s.sig.Results().Len() {
				return s.fail(st.Pos(), "return arity mismatch")
			}
			// Every operand is read before any result is assigned.
			next := make([]localValue, len(x.Results))
			for k, r := range x.Results {
				v, err := s.value(r, s.sig.Results().At(k).Type())
				if err != nil {
					return err
				}
				next[k] = v
			}
			for k, v := range next {
				s.values[s.sig.Results().At(k)] = v
			}
			if i != len(list)-1 {
				return s.fail(st.Pos(), "statements after return are unsupported")
			}
		default:
			return s.fail(st.Pos(), "unsupported statement %T with array locals", st)
		}
	}
	return nil
}

// call lowers a call to a function declared in the same file and returns its
// single result, if it has one. The callee is verified separately; here its
// requires are checked and its ensures are assumed from this point on. Array
// arguments are passed by value, so the callee cannot alias the caller's
// binding.
func (s *arrayLocalState) call(call *ast.CallExpr) (result localValue, hasResult bool, err error) {
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok || call.Ellipsis.IsValid() {
		return result, false, s.fail(call.Pos(), "only direct calls are supported with array locals")
	}
	fn, ok := s.info.Uses[id].(*types.Func)
	if !ok || fn.Pkg() == nil {
		return result, false, s.fail(call.Pos(), "%q is not a function", id.Name)
	}
	sig := fn.Type().(*types.Signature)
	if sig.Variadic() || sig.Results().Len() > 1 || len(call.Args) != sig.Params().Len() {
		return result, false, s.fail(call.Pos(), "only calls with at most one result and matching arguments are supported")
	}
	clauses, ok := s.decls[fn]
	if !ok {
		return result, false, s.fail(call.Pos(), "callee %q has no declaration in this file", id.Name)
	}
	names := localNames{}
	for i, a := range call.Args {
		v := sig.Params().At(i)
		x, err := s.value(a, v.Type())
		if err != nil {
			return result, false, err
		}
		names[v.Name()] = x
	}
	for _, q := range clauses {
		if q.kind != "requires" {
			continue
		}
		y, err := s.pure(q, names)
		if err != nil {
			return result, false, err
		}
		s.goal(y, "callee precondition: "+id.Name, s.position(call.Pos()), id.Name)
	}
	// Read a result slot only through the production guard: a void callee
	// has an empty result tuple, and indexing it is the nil dereference
	// this guard exists to prevent.
	if index, ok := guard.ResultIndex(sig.Results().Len()); ok {
		res := sig.Results().At(index)
		if result, err = s.freshResult(call, id.Name, res.Type()); err != nil {
			return result, false, err
		}
		names[res.Name()], hasResult = result, true
	}
	// The body is proved separately; the Prover refuses this caller's proof
	// until it is, whether or not the callee returns a value.
	s.f.Dependencies = append(s.f.Dependencies, id.Name)
	for _, q := range clauses {
		if q.kind != "ensures" {
			continue
		}
		y, err := s.pure(q, names)
		if err != nil {
			return result, false, err
		}
		s.assumed = and(s.assumed, y)
	}
	return result, hasResult, nil
}

// freshResult declares unconstrained cells for one call. The names are unique
// per call, so two calls can never share or contradict each other's result.
func (s *arrayLocalState) freshResult(call *ast.CallExpr, callee string, t types.Type) (localValue, error) {
	n := localCells(t)
	if n == 0 || n > maxRawArray {
		return localValue{}, s.fail(call.Pos(), "unsupported callee result type %s", t)
	}
	base := fmt.Sprintf("$call%d:%s#", len(s.f.CallResults)+1, callee)
	xs := make([]*Expr, n)
	for i := range xs {
		xs[i] = initializerVariable(base + strconv.Itoa(i))
	}
	s.f.CallResults = append(s.f.CallResults, xs...)
	return localValue{typ: t, cells: xs}, nil
}

// lowerLocalClauseValue resolves a name, a constant-index selection, or an
// array literal to its value; ok is false when the expression has another shape.
func lowerLocalClauseValue(e ast.Expr, names localNames, width int) (v localValue, ok bool, err error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok = names[x.Name]
		return v, ok, nil
	case *ast.IndexExpr:
		base, ok, err := lowerLocalClauseValue(x.X, names, width)
		if err != nil {
			return v, false, err
		}
		if !ok {
			return v, false, fmt.Errorf("indexed base must be a known array")
		}
		a, ok := base.typ.(*types.Array)
		if !ok {
			return v, false, fmt.Errorf("indexed base is not an array")
		}
		n, ok := initializerIntLiteral(x.Index)
		if !ok {
			return v, false, fmt.Errorf("array index must be an integer constant")
		}
		if n < 0 || n >= a.Len() {
			return v, false, fmt.Errorf("array index %d is out of bounds for length %d", n, a.Len())
		}
		return base.at(n), true, nil
	case *ast.CompositeLit:
		t := localClauseType(x.Type)
		if localCells(t) == 0 {
			return v, false, fmt.Errorf("unsupported literal type")
		}
		v, err = lowerLocalClauseLiteral(x, t, names, width)
		return v, err == nil, err
	}
	return v, false, nil
}

// localClauseType resolves `int` and `[N]T`. No declaration in this lane can
// shadow `int`. Any other type is nil.
func localClauseType(e ast.Expr) types.Type {
	switch x := e.(type) {
	case *ast.Ident:
		if x.Name == "int" {
			return types.Typ[types.Int]
		}
	case *ast.ArrayType:
		if x.Len != nil {
			if n, ok := initializerIntLiteral(x.Len); ok {
				if elem := localClauseType(x.Elt); elem != nil {
					return types.NewArray(elem, n)
				}
			}
		}
	}
	return nil
}

// lowerLocalClauseLiteral lowers a positional array literal of type t.
func lowerLocalClauseLiteral(lit *ast.CompositeLit, t types.Type, names localNames, width int) (localValue, error) {
	a, ok := t.(*types.Array)
	if !ok || int64(len(lit.Elts)) != a.Len() {
		return localValue{}, fmt.Errorf("array literal must have exactly one positional element per index")
	}
	out := localValue{typ: t}
	for _, el := range lit.Elts {
		if a.Elem() == types.Typ[types.Int] {
			y, err := lowerLocalClauseExpr(el, names, width)
			if err != nil {
				return localValue{}, err
			}
			if y.Width == 0 {
				return localValue{}, fmt.Errorf("array literal needs integer elements")
			}
			out.cells = append(out.cells, y)
			continue
		}
		var v localValue
		var err error
		if sub, isLit := ast.Unparen(el).(*ast.CompositeLit); isLit && sub.Type == nil {
			v, err = lowerLocalClauseLiteral(sub, a.Elem(), names, width)
		} else if v, ok, err = lowerLocalClauseValue(el, names, width); err == nil && (!ok || !types.Identical(v.typ, a.Elem())) {
			err = fmt.Errorf("array literal element has the wrong type")
		}
		if err != nil {
			return localValue{}, err
		}
		out.cells = append(out.cells, v.cells...)
	}
	return out, nil
}

// lowerLocalClauseExpr lowers a Boolean clause over named scalars, array
// cells at constant indices, and integer literals, using mathematical
// (unbounded) arithmetic. It resolves names through the supplied maps, so
// it never depends on type-checker object identity for re-parsed text.
func lowerLocalClauseExpr(e ast.Expr, names localNames, width int) (*Expr, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		switch x.Name {
		case "true":
			return truth(true), nil
		case "false":
			return truth(false), nil
		}
		if _, ok := names[x.Name]; !ok {
			return nil, fmt.Errorf("undefined name %q", x.Name)
		}
		return lowerLocalClauseInt(x, names, width)
	case *ast.BasicLit:
		if n, ok := initializerIntLiteral(x); ok {
			return initializerNumber(n), nil
		}
		return nil, fmt.Errorf("unsupported literal %s", x.Value)
	case *ast.IndexExpr:
		return lowerLocalClauseInt(x, names, width)
	case *ast.UnaryExpr:
		a, err := lowerLocalClauseExpr(x.X, names, width)
		if err != nil {
			return nil, err
		}
		switch x.Op {
		case token.NOT:
			if a.Width != 0 {
				return nil, fmt.Errorf("! needs a Boolean operand")
			}
			return not(a), nil
		case token.SUB:
			if a.Width == 0 {
				return nil, fmt.Errorf("unary - needs an integer operand")
			}
			return &Expr{Op: "neg", Width: width, Signed: true, Exact: true, Args: []*Expr{a}}, nil
		}
		return nil, fmt.Errorf("unsupported unary operator %s", x.Op)
	case *ast.BinaryExpr:
		op := binaryOps[x.Op]
		if op == "" {
			return nil, fmt.Errorf("unsupported binary operator %s", x.Op)
		}
		// Whole-array equality must be resolved before either operand is
		// lowered as a scalar, so an array name never collapses to a cell.
		if op == "eq" || op == "ne" {
			ay, aok, err := lowerLocalClauseValue(x.X, names, width)
			if err != nil {
				return nil, err
			}
			by, bok, err := lowerLocalClauseValue(x.Y, names, width)
			if err != nil {
				return nil, err
			}
			if aok && ay.typ != types.Typ[types.Int] || bok && by.typ != types.Typ[types.Int] {
				if !aok || !bok || !types.Identical(ay.typ, by.typ) {
					return nil, fmt.Errorf("array equality needs two arrays of one type")
				}
				y := truth(true)
				for i := range ay.cells {
					y = and(y, boolean("eq", ay.cells[i], by.cells[i]))
				}
				if op == "ne" {
					y = not(y)
				}
				return y, nil
			}
		}
		a, err := lowerLocalClauseExpr(x.X, names, width)
		if err != nil {
			return nil, err
		}
		b, err := lowerLocalClauseExpr(x.Y, names, width)
		if err != nil {
			return nil, err
		}
		if a.Width != b.Width {
			return nil, fmt.Errorf("operand shape mismatch for %s", x.Op)
		}
		arith := op == "add" || op == "sub" || op == "mul"
		if arith {
			if a.Width == 0 {
				return nil, fmt.Errorf("%s needs integer operands", op)
			}
			return &Expr{Op: op, Width: width, Signed: true, Exact: true, Args: []*Expr{a, b}}, nil
		}
		if a.Width == 0 && (op == "lt" || op == "le" || op == "gt" || op == "ge") {
			return nil, fmt.Errorf("%s needs integer operands", op)
		}
		if a.Width != 0 && op != "eq" && op != "ne" && op != "lt" && op != "le" && op != "gt" && op != "ge" {
			return nil, fmt.Errorf("%s needs Boolean operands", op)
		}
		return boolean(op, a, b), nil
	case *ast.CallExpr:
		// `len(a)` / `cap(a)` on a fixed array is its static length.
		id, ok := x.Fun.(*ast.Ident)
		if !ok || (id.Name != "len" && id.Name != "cap") || len(x.Args) != 1 || x.Ellipsis.IsValid() {
			if ok && id.Name == "acc" {
				return nil, fmt.Errorf("acc is only supported as a top-level conjunct")
			}
			return nil, fmt.Errorf("unsupported call in array clause")
		}
		arg, ok, err := lowerLocalClauseValue(x.Args[0], names, width)
		if err != nil {
			return nil, err
		}
		a, isArray := arg.typ.(*types.Array)
		if !ok || !isArray {
			return nil, fmt.Errorf("%s needs a known array", id.Name)
		}
		return initializerNumber(a.Len()), nil
	}
	return nil, fmt.Errorf("unsupported clause expression %T", ast.Unparen(e))
}

// lowerLocalClauseInt lowers a selection that must denote one integer.
func lowerLocalClauseInt(e ast.Expr, names localNames, width int) (*Expr, error) {
	v, ok, err := lowerLocalClauseValue(e, names, width)
	if err != nil {
		return nil, err
	}
	if !ok || v.typ != types.Typ[types.Int] {
		return nil, fmt.Errorf("an array is only supported in an equality")
	}
	return v.cells[0], nil
}

// assertion checks the conjuncts in order. This function permanently holds
// full permission to every cell of its own shared variables: arguments and
// results are copies, so nothing can take it away. What can fail is demanding
// more than that within one assertion, where `&&` adds permissions up.
func (s *arrayLocalState) assertion(q localAnnotation) error {
	now := localNames{}
	for v := range s.values {
		now[v.Name()], _ = s.read(v)
	}
	parts, err := s.conjuncts(q, now)
	if err != nil {
		return err
	}
	demanded := map[localLoc]int64{}
	held := truth(true)
	flush := func() {
		if held.Op != "const" || held.Bits != 1 {
			s.goal(held, "assertion", q.pos, "")
		}
		held = truth(true)
	}
	for _, part := range parts {
		if part.access == nil {
			held = and(held, part.pure)
			continue
		}
		flush()
		most := int64(0)
		for i := range int64(len(part.access.cells)) {
			cell := localLoc{part.access.loc.root, part.access.loc.offset + i}
			demanded[cell]++
			most = max(most, demanded[cell])
		}
		s.goal(boolean("le", initializerNumber(most), initializerNumber(1)), "assertion permission", q.pos, "")
	}
	if len(demanded) == 0 {
		s.goal(held, "assertion", q.pos, "")
	} else {
		flush()
	}
	return nil
}

// endsWithReturn reports whether a statement is a `return` at this level
// (a block or if-statement ending in return does not count: Go still
// requires a trailing return for named results).
func endsWithReturn(st ast.Stmt) bool {
	_, ok := st.(*ast.ReturnStmt)
	return ok
}
