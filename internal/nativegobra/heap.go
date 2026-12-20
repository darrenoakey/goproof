package nativegobra

import (
	"fmt"
	"math/big"
	"strconv"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

func heapWitness(h *front.HeapLayout, values map[string]uint64) ([]Parameter, error) {
	return heapWitnessWithMath(h, values, nil)
}

func heapWitnessWithMath(h *front.HeapLayout, values map[string]uint64, exact map[string]*big.Int) ([]Parameter, error) {
	render := func(key string) (string, error) {
		if h.Mathematical {
			if v := exact[key]; v != nil {
				return v.String(), nil
			}
			return "", fmt.Errorf("missing mathematical heap binding %s", key)
		}
		v, ok := values[key]
		if !ok || h.Width == 0 && v > 1 {
			return "", fmt.Errorf("missing abstract heap binding %s", key)
		}
		return format(&front.Expr{Width: h.Width, Signed: h.Width > 0}, v), nil
	}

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
			v, err := render("$heap-entry-" + strconv.Itoa(cell))
			if err != nil {
				return nil, err
			}
			entries = append(entries, Parameter{Name: "entry " + label, Value: v})
			seen[cell] = true
		}
	}
	for i, name := range h.Scalars {
		v, err := render("$heap-scalar-" + strconv.Itoa(i))
		if err != nil {
			return nil, err
		}
		entries = append(entries, Parameter{Name: name, Value: v})
	}
	return entries, nil
}
