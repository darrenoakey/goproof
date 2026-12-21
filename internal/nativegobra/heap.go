package nativegobra

import (
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"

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
	// Record-field countermodels identify the exact field paths and the
	// captured entry values behind them. Havoc variables are values from
	// a modular call summary, never a concrete execution witness.
	for i, name := range h.Pointers {
		cell := h.Layouts[which][i]
		if cell == 0 {
			continue
		}
		for fi, field := range h.Fields {
			key := "$fieldperm-entry-" + strconv.Itoa(cell) + "-" + field
			if fi == 0 {
				key = "$heap-entry-" + strconv.Itoa(cell)
			}
			v, err := render(key)
			if err != nil {
				return nil, err
			}
			entries = append(entries, Parameter{Name: name + "." + field + " (entry)", Value: v})
		}
	}
	var havocKeys []string
	source := values
	if h.Mathematical {
		source = make(map[string]uint64, len(exact))
		for k := range exact {
			source[k] = 1
		}
	}
	for k := range source {
		if strings.HasPrefix(k, "$fieldperm-havoc-") {
			havocKeys = append(havocKeys, k)
		}
	}
	slices.Sort(havocKeys)
	for _, k := range havocKeys {
		v, err := render(k)
		if err != nil {
			return nil, err
		}
		entries = append(entries, Parameter{Name: k + " (post-call module summary, not concrete execution)", Value: v})
	}
	return entries, nil
}
