package smtlib_test

import (
	"bufio"
	"context"
	"fmt"
	"io"
	"strings"
	"testing"

	"github.com/darrenoakey/goproof/solver/idl/smtlib"
)

func run(t *testing.T, commands string) string {
	t.Helper()
	var out strings.Builder
	if err := smtlib.Run(context.Background(), strings.NewReader(commands), &out); err != nil {
		t.Fatalf("%v; output:\n%s", err, out.String())
	}
	return out.String()
}

func TestSolveEnvelopeAndModels(t *testing.T) {
	out := run(t, `
        ; An ordinary service opens after a time far beyond two's complement.
        (get-info :version)
        (set-option :print-success true)
        (set-option :produce-models true)
        (set-logic QF_IDL)
        (declare-fun opens () Int)
        (declare-const late Int)
        (declare-const ready Bool)
        (assert (= opens 184467440737095516160000))
        (assert (= late (+ opens 30)))
        (assert (or ready (<= late opens)))
        (check-sat)
        (get-model)
        (push 1)
        (assert (not ready))
        (check-sat)
        (pop 1)
        (check-sat)
        (exit)
    `)
	for _, expected := range []string{
		`(:version "idl-preview-1")`, "success\n", "\nsat\n", "\nunsat\n",
		"(define-fun opens () Int 184467440737095516160000)",
		"(define-fun late () Int 184467440737095516160030)", "(define-fun ready () Bool true)",
	} {
		if !strings.Contains(out, expected) {
			t.Fatalf("missing %q from:\n%s", expected, out)
		}
	}
	if !strings.HasSuffix(out, "\nunsat\nsuccess\nsat\n") || strings.Contains(out, "~goproof!") {
		t.Fatalf("bad scope history or auxiliary model disclosure:\n%s", out)
	}
}

func TestPipeRespondsBeforeEndOfInput(t *testing.T) {
	input, send := io.Pipe()
	receive, output := io.Pipe()
	defer func() {
		_ = input.Close()
		_ = send.Close()
		_ = receive.Close()
		_ = output.Close()
	}()
	done := make(chan error, 1)
	go func() {
		done <- smtlib.Run(context.Background(), input, output)
	}()
	if _, err := fmt.Fprintln(send, "(set-logic QF_IDL)(push 1)(assert false)(check-sat)"); err != nil {
		t.Fatal(err)
	}
	r := bufio.NewReader(receive)
	if line, err := r.ReadString('\n'); line != "unsat\n" || err != nil {
		t.Fatalf("stream response is %q, %v", line, err)
	}
	if _, err := fmt.Fprintln(send, "(pop 1)(check-sat)(exit)"); err != nil {
		t.Fatal(err)
	}
	if line, err := r.ReadString('\n'); line != "sat\n" || err != nil {
		t.Fatalf("stream response is %q, %v", line, err)
	}
	if err := <-done; err != nil {
		t.Fatal(err)
	}
}

func TestRejectsTheoriesAndOptionsInsteadOfDroppingThem(t *testing.T) {
	for _, text := range []string{
		`(set-logic AUFLIA)(check-sat)`,
		`(set-option :smt.qi.eager_threshold 100)(check-sat)`,
		`(set-logic QF_IDL)(declare-fun f (Int) Int)`,
		`(set-logic QF_IDL)(declare-const r Real)`,
		`(set-logic QF_IDL)(assert (forall ((n Int)) true))`,
		`(set-logic QF_IDL)(declare-const x Int)(assert (<= (+ x x) 10))`,
		`(set-logic QF_IDL)(declare-const p Int)(assert (>= p 1))(get-model)`,
		`(set-logic QF_IDL)(pop 1)(check-sat)`,
		`(set-logic QF_IDL)(assert (<= 3 5)`,
		`(set-logic QF_IDL)(declare-const |quoted| Int)`,
	} {
		var out strings.Builder
		if err := smtlib.Run(context.Background(), strings.NewReader(text), &out); err == nil || out.Len() != 0 {
			t.Fatalf("want error and no false response for %q, got %q %v", text, out.String(), err)
		}
	}
}

func TestOrderAndLogicalConnectives(t *testing.T) {
	out := run(t, `(set-logic QF_IDL)
        (declare-const x Int)(declare-const y Int)(declare-const z Int)
        (assert (< (+ x 2) y))(assert (<= (- z 1) y))
        (assert (>= x z))(assert (distinct (+ z 1) (+ x 1)))
        (push 1)
        (assert (not (=> (and (> y x) (>= x z)) (< z y))))
        (check-sat)(pop 1)(check-sat)`)
	if out != "unsat\nsat\n" {
		t.Fatalf("solver response: %s", out)
	}
}

func TestGlobalAndScopedDeclarations(t *testing.T) {
	out := run(t, `(set-logic QF_IDL)(set-option :produce-models true)
        (push 1)(declare-const temporary Int)
        (set-option :global-decls true)
        (push 1)(declare-const lasting Int)(assert (< lasting 0))(pop 1)
        (assert (< lasting 5))(pop 1)
        (assert (= lasting 10))(check-sat)(get-model)`)
	if !strings.Contains(out, "(define-fun lasting () Int 10)") || strings.Contains(out, "temporary") {
		t.Fatal(out)
	}
}
