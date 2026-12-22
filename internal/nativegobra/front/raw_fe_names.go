package front

import (
	"fmt"
	"go/ast"
)

// uniqueLocals gives every local variable of a function a name of its own. The
// executor has one variable per name, so a name in an inner scope would
// otherwise overwrite the one that it hides, and a proof could rest on that.
// Parameters, results, bound variables and names in the header of an if, a for or
// a switch are all included, as are locals that hide a member of the package.
//
// The first variable keeps its name. A new name has a "$", which no source can
// contain. It runs on checked files only: c.uses then has every use of a local.
func (c *feCheck) uniqueLocals() error {
	fresh := map[*feEntity]string{}
	for fn, locals := range c.locals {
		if fn == nil {
			for _, n := range locals {
				return unsupported(c.f.at(n.id.Pos()), "variable %s outside a function", n.id.Name)
			}
			continue
		}
		taken := map[string]bool{}
		for i, n := range locals {
			if taken[n.id.Name] || c.pkg[n.id.Name] != nil || feBasic(n.id.Name) != nil || feForeign[n.id.Name] {
				fresh[n] = fmt.Sprintf("%s$%d", n.id.Name, i+1)
			}
			taken[n.id.Name] = true
		}
	}
	for id, n := range c.uses {
		if name := fresh[n]; name != "" {
			id.Name = name
		}
	}
	// A variable that no use led to would keep a name that is no longer its own.
	var lost error
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && lost == nil {
			if _, read := c.types[id]; read && c.uses[id] == nil && feBasic(id.Name) == nil {
				switch id.Name {
				case "true", "false", "nil", "iota", "_":
				default:
					lost = unsupported(c.f.at(id.Pos()), "name %s was not resolved", id.Name)
				}
			}
		}
		return true
	})
	return lost
}
