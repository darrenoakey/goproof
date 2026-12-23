package nativegobra_test

import (
	"os"
	"path/filepath"
	"testing"
)

// TestSuchThatPosition: whatever fails in the condition of an assign such that is reported
// where the condition starts, without its parentheses, as Gobra does (ViperWriter.scala:423,
// ParseTreeTranslator.scala:1120; V1 of CROSS-inventory.md). Written before the code.
func TestSuchThatPosition(t *testing.T) {
	const none = "assign_such_that_error:assign_such_that_no_witness_error"
	for _, row := range []struct{ name, cond, line string }{
		{"an index inside", "i != 7 &&\n\t\ta[i] == a[0]", "4"},
		{"parentheses", "(\n\t\ti > 7 &&\n\t\ti < 7)", "5"},
		{"parentheses and an index", "((\n\t\ti != 7 &&\n\t\ta[i] == a[0]))", "5"},
	} {
		path := filepath.Join(t.TempDir(), "position.gobra")
		src := "package position\n\nfunc f(a [4]int) {\n\tvar i int :| " + row.cond + "\n}\n"
		if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
		if got, reason := decideFlow(t, path, nil); got != "position.gobra:"+row.line+" "+none {
			t.Errorf("%s: %s (%s), want line %s", row.name, got, reason, row.line)
		}
	}
}
