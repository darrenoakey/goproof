package nativegobra_test

import "testing"

func TestNativeSignedDivisionAndRemainder(t *testing.T) {
	const body = "func Available(x, load int8) (available int8) { return x % load }"
	c := invoke(t, "// @ requires x < 0 && load > 0\n// @ ensures available <= 0", body)
	if c.Status != "proved" {
		t.Fatalf("Go truncation sign rule: %+v", c)
	}
	c = invoke(t, "// @ requires x == -7 && load == 3\n// @ ensures available == -2", "func Available(x,load int8) (available int8) { return x / load }")
	if c.Status != "proved" {
		t.Fatalf("-7/3 must truncate toward zero: %+v", c)
	}
	c = invoke(t, "// @ ensures true", body)
	if c.Status != "counterexample" || c.Reason != "division by zero" || c.Parameters[1].Value != "0" {
		t.Fatalf("zero divisor needs replayed model: %+v", c)
	}
}

func TestNativeSignedQuotientOverflow(t *testing.T) {
	c := invoke(t, "// @ requires load == -1\n// @ ensures true", "func Available(x, load int8) (available int8) { return x / load }")
	if c.Status != "counterexample" || c.Reason != "integer overflow: div" || len(c.Parameters) != 2 || c.Parameters[0].Value != "-128" || c.Parameters[1].Value != "-1" {
		t.Fatalf("minimum signed / -1 needs the checked overflow obligation: %+v", c)
	}
	c = invoke(t, "// @ requires load == -1\n// @ ensures available == 0", "func Available(x, load int8) (available int8) { return x % load }")
	if c.Status != "proved" {
		t.Fatalf("minimum signed %% -1 still equals zero: %+v", c)
	}
}
