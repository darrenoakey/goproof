package main

import (
	"context"
	"strings"
	"testing"
)

func TestConstantTypeRejectionRequiresEveryExactSite(t *testing.T) {
	const body = "package p\nconst A = int8(300)\nconst B = int8(1) & uint8(1)\n"
	for _, row := range []struct {
		name, source, oracle, want string
		diagnostics                []diagnostic
	}{
		{"both", body, "type-error", matched, []diagnostic{{Kind: "type_error", Line: 2}, {Kind: "type_error", Line: 3}}},
		{"too few", strings.Replace(body, "int8(300)", "int8(30)", 1), "type-error", mismatch, []diagnostic{{Kind: "type_error", Line: 2}, {Kind: "type_error", Line: 3}}},
		{"same count but wrong sites", body, "type-error", mismatch, []diagnostic{{Kind: "type_error", Line: 2}, {Kind: "type_error", Line: 4}}},
		{"wrong known column", body, "type-error", mismatch, []diagnostic{{Kind: "type_error", Line: 2, Column: 1}, {Kind: "type_error", Line: 3}}},
		{"not proof", body, "verified", mismatch, nil},
		{"unhandled syntax", "package p\nghost var a int\n" + body, "type-error", unsupported, []diagnostic{{Kind: "type_error", Line: 2}}},
	} {
		t.Run(row.name, func(t *testing.T) {
			f := fixture{Path: "reference/inventory.gobra", source: []byte(row.source), Reference: &reference{Verdict: row.oracle, Diagnostics: row.diagnostics}}
			result := replayCase(context.Background(), f)
			if result.Status != row.want || len(result.Observed) != 0 {
				t.Fatalf("got %s (%s), want %s; diagnostics: %+v", result.Status, result.Detail, row.want, result.Diagnostics)
			}
		})
	}
}
