package front

import (
	"cmp"
	"go/token"
	"slices"
)

// members lists the imports and the constants of p, and says in out whether p
// declares no function. They are all that p can have besides functions: the
// loader refuses a file with any other declaration. It returns an error for a
// constant whose value is not known: nothing may be claimed of its package.
func (p *pkgPackage) members(out *Program) error {
	add := func(kind, name string, at token.Pos) {
		out.Members = append(out.Members, PackageMember{Kind: kind, Name: name, Position: p.at(at)})
	}
	for _, f := range p.files {
		for _, imp := range f.imports {
			add("import", imp.path, imp.pos)
		}
	}
	for name, c := range p.consts {
		if c.kind != "int" && c.kind != "bool" {
			return unsupported(p.at(c.pos), "constant %s, whose value is not modelled", name)
		}
		add("const", name, c.pos)
	}
	slices.SortFunc(out.Members, func(a, b PackageMember) int {
		return cmp.Or(cmp.Compare(a.Position.Filename, b.Position.Filename), cmp.Compare(a.Position.Offset, b.Position.Offset))
	})
	out.NoFunction = len(p.funcs) == 0 && len(out.Outside) == 0
	return nil
}
