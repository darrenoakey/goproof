package nativegobra

import (
	"fmt"
	"strconv"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func heapWitness(h *front.HeapLayout, values map[string]uint64) ([]Parameter, error) {
	which, ok := values["$heap-layout"]
	if !ok || which >= uint64(len(h.Layouts)) || len(h.Layouts[which]) != len(h.Pointers) {
		return nil, fmt.Errorf("countermodel does not select a valid abstract heap layout")
	}
	entries := make([]Parameter, 0, len(h.Pointers)*2)
	seen := make(map[int]bool)
	for i, name := range h.Pointers {
		cell := h.Layouts[which][i]
		if cell == 0 {
			entries = append(entries, Parameter{Name: name, Value: "nil"})
			continue
		}
		label := "cell " + strconv.Itoa(cell)
		entries = append(entries, Parameter{Name: name, Value: label})
		if !seen[cell] {
			v, ok := values["$heap-entry-"+strconv.Itoa(cell)]
			if !ok || h.Width == 0 && v > 1 {
				return nil, fmt.Errorf("missing abstract entry state for %s", label)
			}
			entries = append(entries, Parameter{Name: "entry " + label, Value: format(&front.Expr{Width: h.Width, Signed: h.Width > 0}, v)})
			seen[cell] = true
		}
	}
	for i, name := range h.Scalars {
		v, ok := values["$heap-scalar-"+strconv.Itoa(i)]
		if !ok {
			return nil, fmt.Errorf("missing heap model scalar %s", name)
		}
		entries = append(entries, Parameter{Name: name, Value: format(&front.Expr{Width: h.Width, Signed: true}, v)})
	}
	return entries, nil
}
