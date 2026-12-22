package front

import "github.com/darrenoakey/goproof/internal/nativegobra/heap"

// HeapLayout describes an abstract heap model. It is not a concrete Go
// argument tuple and its cells are identities, not physical addresses.
// Scalars lists admitted source parameter names alongside that layout.
type HeapLayout struct {
	Width        int
	Mathematical bool
	Pointers     []string
	Scalars      []string
	Fields       []string // record field names when Pointers are record cells
	Layouts      [][]int  // 0 denotes nil; positive numbers identify cells
}

func translateHeap(src heap.Function) Function {
	f := Function{Name: src.Name, Position: src.Position, Dependencies: src.Dependencies, Heap: &HeapLayout{Pointers: src.Pointers, Width: src.Width, Mathematical: src.Mathematical, Scalars: src.Scalars, Fields: src.Fields}}
	f.HasModularRecordCalls = len(src.Fields) != 0 && len(src.Dependencies) != 0
	if src.WithoutEnsures != nil {
		strict := translateHeap(*src.WithoutEnsures)
		f.WithoutEnsures = &strict
	}
	for _, l := range src.Layouts {
		f.Heap.Layouts = append(f.Heap.Layouts, l.References)
	}
	seen := make(map[*heap.Expr]*Expr)
	var term func(*heap.Expr) *Expr
	term = func(x *heap.Expr) *Expr {
		if y := seen[x]; y != nil {
			return y
		}
		y := &Expr{Op: x.Op, Width: x.Width, Signed: x.Signed, Bits: x.Bits, Name: x.Name, Exact: x.Exact, MathInt: x.MathInt}
		seen[x] = y
		for _, a := range x.Args {
			y.Args = append(y.Args, term(a))
		}
		return y
	}
	for _, arg := range src.Inputs {
		f.Inputs = append(f.Inputs, term(arg))
	}
	for _, a := range src.Assumptions {
		f.Assumptions = append(f.Assumptions, term(a))
	}
	for _, g := range src.Goals {
		f.Goals = append(f.Goals, Goal{Condition: term(g.Condition), Position: g.Position, Reason: g.Reason, ModelBoundary: g.ModelBoundary})
	}
	return f
}
