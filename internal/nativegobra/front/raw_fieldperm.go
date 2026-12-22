package front

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"sort"

	"github.com/darrenoakey/goproof/internal/nativegobra/heap"
)

// fieldAssertMarker builds `_ = (v == v)` reads for the base variables of
// one source assertion, at the assertion's own position. Selector field
// names are not variables and are never read. With no variables it falls
// back to an empty marker, which the heap loader still has to consume.
func fieldAssertMarker(spec specification, at token.Pos) (ast.Stmt, error) {
	e, err := parser.ParseExpr(spec.arg)
	if err != nil {
		return nil, unsupported(spec.pos, "invalid raw record assertion: %v", err)
	}
	var lhs, rhs []ast.Expr
	seen := make(map[string]bool)
	var visit func(n ast.Expr)
	visit = func(n ast.Expr) {
		switch x := n.(type) {
		case *ast.SelectorExpr:
			visit(x.X) // read the base variable, never the field name
		case *ast.Ident:
			if !seen[x.Name] && x.Name != "true" && x.Name != "false" && x.Name != "nil" && x.Name != "old" && x.Name != "acc" {
				seen[x.Name] = true
				lhs = append(lhs, &ast.Ident{NamePos: at, Name: "_"})
				rhs = append(rhs, &ast.BinaryExpr{X: &ast.Ident{NamePos: at, Name: x.Name}, OpPos: at, Op: token.EQL, Y: &ast.Ident{NamePos: at, Name: x.Name}})
			}
		case *ast.BinaryExpr:
			visit(x.X)
			visit(x.Y)
		case *ast.UnaryExpr:
			visit(x.X)
		case *ast.ParenExpr:
			visit(x.X)
		case *ast.CallExpr:
			for _, a := range x.Args {
				visit(a)
			}
		}
	}
	visit(e)
	if len(lhs) == 0 {
		return &ast.EmptyStmt{Semicolon: at, Implicit: true}, nil
	}
	return &ast.AssignStmt{Lhs: lhs, TokPos: at, Tok: token.ASSIGN, Rhs: rhs}, nil
}

// loadRawFieldPerm owns raw snapshots that use record-field permissions
// (acc(&ptr.field, ...) / field selectors). It is selected only by the
// distinct dispatch in scanGobra; the scalar heap loader is untouched.
// Checked integer mode belongs to a separate lane and is refused here so
// the two record fragments cannot silently share semantics.
func loadRawFieldPerm(fset *token.FileSet, file *ast.File, specs map[int][]specification, assertions map[int]specification, shared map[int]token.Position, opts RawOptions, width int, arch string) (*Program, error) {
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	name := pos(file.Pos()).Filename
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(pos(file.Pos()), "record field permissions are supported only in raw mathematical mode")
	}
	if len(file.Decls) == 0 {
		return nil, unsupported(pos(file.Pos()), "raw record package has no declarations")
	}
	contracts := &heap.RawFieldContracts{ByFunction: make(map[*ast.FuncDecl][]heap.ContractLine), Asserts: make(map[*ast.FuncDecl][]heap.ContractLine)}
	positions := fset.File(file.Pos())
	contracts.Shared = make(map[token.Pos]bool, len(shared))
	for offset := range shared {
		contracts.Shared[positions.Pos(offset)] = false
	}
	var funcs []*ast.FuncDecl
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			if d.Tok != token.TYPE && d.Tok != token.CONST {
				return nil, unsupported(pos(decl.Pos()), "raw record package supports only constants and a struct type declaration beside functions")
			}
		case *ast.FuncDecl:
			funcs = append(funcs, d)
			where := pos(d.Pos()).Offset
			for _, q := range specs[where] {
				if q.kind != "requires" && q.kind != "ensures" {
					return nil, unsupported(q.pos, "unsupported raw record function qualifier %q", q.kind)
				}
				contracts.ByFunction[d] = append(contracts.ByFunction[d], heap.ContractLine{Pos: positions.Pos(q.pos.Offset), Text: q.kind + " " + q.arg})
			}
			delete(specs, where)
		default:
			return nil, unsupported(pos(decl.Pos()), "raw record package has an unsupported declaration")
		}
	}
	if len(specs) != 0 {
		return nil, unsupported(pos(file.Pos()), "detached raw record specification")
	}
	// Attach body assertions to their owning function, in source order.
	var assertList []specification
	for _, q := range assertions {
		assertList = append(assertList, q)
	}
	sort.Slice(assertList, func(i, j int) bool { return assertList[i].pos.Offset < assertList[j].pos.Offset })
	for _, q := range assertList {
		attached := false
		for _, fn := range funcs {
			if fn.Body != nil && q.pos.Offset > pos(fn.Body.Pos()).Offset && q.pos.Offset < pos(fn.Body.End()).Offset {
				contracts.Asserts[fn] = append(contracts.Asserts[fn], heap.ContractLine{Pos: positions.Pos(q.pos.Offset), Text: q.kind + " " + q.arg})
				attached = true
				break
			}
		}
		if !attached {
			return nil, unsupported(q.pos, "raw record assertion outside a function body")
		}
	}
	// Assertion markers are `0` expression statements in the blanked body.
	// Replace each with a source-scoped synthetic read of exactly the
	// variables its reattached assertion reads (the opaqueAssertMarker
	// pattern, adapted so field selectors read their base variable only),
	// so go/types sees assert-only locals as used. The heap loader must
	// consume every marker (it fails otherwise); no diagnostic is muted.
	for _, fn := range funcs {
		if fn.Body == nil {
			continue
		}
		var markerErr error
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			if markerErr != nil {
				return false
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
				lit, ok := ast.Unparen(ex.X).(*ast.BasicLit)
				if ok && lit.Value == "0" {
					if spec, isAssert := assertions[pos(ex.Pos()).Offset]; isAssert {
						marker, err := fieldAssertMarker(spec, ex.Pos())
						if err != nil {
							markerErr = err
							return false
						}
						blk.List[i] = marker
					}
				}
			}
			return true
		})
		if markerErr != nil {
			return nil, markerErr
		}
	}
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	info := typeInfo()
	info.Selections = make(map[*ast.SelectorExpr]*types.Selection)
	pkg, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	if err != nil {
		return nil, err
	}
	p := &Program{Package: pkg.Name(), Files: []string{name}}
	for _, fn := range funcs {
		f, err := heap.LowerRawFields(fset, pkg, file, fn, contracts, info)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, translateHeap(f))
	}
	if len(p.Functions) == 0 {
		return nil, unsupported(pos(file.Pos()), "raw record package has no functions")
	}
	for at, used := range contracts.Shared {
		if !used {
			return nil, unsupported(shared[pos(at).Offset], "@ does not mark a supported variable declaration")
		}
	}
	// Every function is inside the supported subset, so these are source type
	// errors and not gaps. The file is never handed to a prover.
	if len(contracts.TypeErrors) != 0 {
		rejected := &RawTypeErrors{}
		for _, e := range contracts.TypeErrors {
			rejected.issues = append(rejected.issues, RawTypeDiagnostic{pos(e.Pos), e.Text})
		}
		return nil, rejected
	}
	if err := p.validateCallDAG(); err != nil {
		return nil, err
	}
	return p, nil
}

// rawSharedRecordStart selects files that share struct variables. The array
// lane owns `@` in every other file.
func rawSharedRecordStart(ts []rawToken) bool {
	return slices.ContainsFunc(ts, rawSharedMark) && slices.ContainsFunc(ts, func(t rawToken) bool { return t.tok == token.STRUCT })
}

// loadRawSharedRecords takes the marks out of the text and hands the file, with
// their places, to the record lane alone. That lane refuses any it cannot use.
func loadRawSharedRecords(name string, src []byte, ts []rawToken, opts RawOptions, width int, arch string) (*Program, error) {
	body, shared := bytes.Clone(src), make(map[int]token.Position)
	var rest []rawToken
	for i, t := range ts {
		if !rawSharedMark(t) {
			rest = append(rest, t)
			continue
		}
		if i == 0 || ts[i-1].tok != token.IDENT {
			return nil, unsupported(t.pos, "@ must follow a declared name")
		}
		shared[ts[i-1].pos.Offset] = t.pos
		blank(body, t)
	}
	var mode rawScanMode
	text, specs, assertions, err := scanGobra(name, body, rest, opts.Overflow, &mode)
	if err != nil {
		return nil, err
	}
	if !mode.fieldPerm || mode.ghostLoop.active {
		return nil, unsupported(ts[0].pos, "shared struct variables are supported only with record permissions")
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, text, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	return loadRawFieldPerm(fset, file, specs, assertions, shared, opts, width, arch)
}
