package front

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/darrenoakey/goproof/internal/nativegobra/heap"
)

type rawScanMode struct {
	heap, opaque bool
	mathArray    bool
	fieldPerm    bool // record-field lane: acc(&ptr.field, ...) or field selectors in heap mode
	ghostLoop    rawGhostLoopScan
}

func rawQuestion(t rawToken) bool { return t.tok == token.ILLEGAL && t.lit == "?" }

func rawHeapContractToken(t rawToken, clause string) bool {
	if rawQuestion(t) || t.tok == token.COLON {
		return clause == "ensures"
	}
	if t.tok == token.INT {
		return rawConstantLiteral(t.lit)
	}
	if t.tok == token.IDENT && (t.lit == "acc" || t.lit == "nil") {
		return true
	}
	// Comma is used only inside acc: semantic validation still rejects
	// unsupported calls and permission assertions within conditional arms.
	return t.tok == token.COMMA || gobraTermToken(t, true, false)
}

// loadRawHeap owns a homogeneous raw pointer package. It never silently
// ignores an ordinary function, declaration, assertion or raw qualifier.
// Go checks only the executable source; raw contracts retain source offsets
// in an out-of-band table and go straight to the shared heap elaborator.
func loadRawHeap(fset *token.FileSet, file *ast.File, specs map[int][]specification, assertions map[int]specification, opts RawOptions, width int, arch string) (*Program, error) {
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	name := pos(file.Pos()).Filename
	if len(assertions) != 0 {
		// AST validation is not allowed to drop body assertions.
		var first token.Position
		for _, c := range assertions {
			if !first.IsValid() || c.pos.Offset < first.Offset {
				first = c.pos
			}
		}
		return nil, unsupported(first, "raw heap body assertions are unsupported")
	}
	if len(file.Decls) == 0 {
		return nil, unsupported(pos(file.Pos()), "raw heap package has no declarations")
	}
	positions := fset.File(file.Pos())
	pure := make(map[int]bool)
	if opts.Overflow {
		if err := validateRawPure(fset, file, specs, pure, true); err != nil {
			return nil, err
		}
	}
	var scalarDecls []ast.Decl
	contracts := &heap.RawContracts{ByFunction: make(map[*ast.FuncDecl][]heap.ContractLine), CheckedIntegers: opts.Overflow}
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil || fn.Name.Name == "init" || fn.Name.Name == "_" || fn.Name.Name == "true" || fn.Name.Name == "false" || gobraScalarType(fn.Name.Name, true) {
			return nil, unsupported(pos(decl.Pos()), "raw heap requires a homogeneous package of ordinary pointer functions")
		}
		if !heap.Applicable(fn) {
			if !opts.Overflow {
				return nil, unsupported(pos(fn.Pos()), "raw heap requires a homogeneous package of ordinary pointer functions unless checked overflow is enabled")
			}
			scalarDecls = append(scalarDecls, fn)
			continue
		}
		if pure[pos(fn.Pos()).Offset] {
			return nil, unsupported(pos(fn.Pos()), "raw pure heap inputs are unsupported")
		}
		if err := lowerRawHeapShortLocals(fset, fn.Body); err != nil {
			return nil, err
		}
		where := pos(fn.Pos()).Offset
		for _, q := range specs[where] {
			if q.kind != "requires" && q.kind != "ensures" {
				return nil, unsupported(q.pos, "unsupported raw heap function qualifier %q", q.kind)
			}
			contracts.ByFunction[fn] = append(contracts.ByFunction[fn], heap.ContractLine{Pos: positions.Pos(q.pos.Offset), Text: q.kind + " " + q.arg})
		}
		delete(specs, where)
	}
	scalarFile := &ast.File{Name: file.Name, Decls: scalarDecls}
	if err := validateGobraAST(fset, scalarFile, map[int]specification{}, map[*ast.EmptyStmt]specification{}, opts.Overflow); err != nil {
		return nil, err
	}
	scalarSpecs := make(map[*ast.FuncDecl]*rawFunctionSpec)
	for _, d := range scalarDecls {
		fn := d.(*ast.FuncDecl)
		at := pos(fn.Pos()).Offset
		scalarSpecs[fn] = &rawFunctionSpec{clauses: specs[at], checkedInteger: true}
		delete(specs, at)
	}
	if len(specs) != 0 {
		return nil, unsupported(pos(file.Pos()), "detached raw heap specification")
	}
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	info := typeInfo()
	pkg, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	if err != nil {
		return nil, err
	}
	p := &Program{Package: pkg.Name(), Files: []string{name}}
	catalog := newCallCatalog(fset, pkg)
	for _, d := range scalarDecls {
		fn := d.(*ast.FuncDecl)
		catalog.add(info, fn, scalarSpecs[fn])
	}
	for _, decl := range file.Decls {
		fn := decl.(*ast.FuncDecl)
		if raw := scalarSpecs[fn]; raw != nil {
			f, err := lowerFunction(catalog, info, fn, nil, nil, width)
			if err != nil {
				return nil, err
			}
			p.Functions = append(p.Functions, f)
			continue
		}
		f, err := heap.LowerRaw(fset, pkg, file, fn, width, contracts, info)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, translateHeap(f))
	}
	if err := p.validateCallDAG(); err != nil {
		return nil, err
	}
	return p, nil
}
