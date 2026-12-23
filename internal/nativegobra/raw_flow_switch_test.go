package nativegobra_test

import "testing"

// The controls of both kinds of switch on the shared path. The expectations follow
// from docs/parity-lanes/flow/SEMANTICS.md; Gobra was not run on them. Every function
// has a preserves, which the package lane refuses. "undecided|X" waits for a lane that
// lowers the values in question, and X is Gobra's answer.

func TestFlowSwitch(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		ensures   = " postcondition_error:assertion_error"
		requires  = " precondition_error:assertion_error"
	)
	const next = "requires x > 0\nensures r == x + 1\nfunc next(x int) (r int) {\n\treturn x + 1\n}\n\n" // six lines
	flowTable(t, [][3]string{
		{"with a value", "preserves true\nensures x == 1 ==> r == 10\nensures x != 1 && x != 2 ==> r == 30\nfunc f(x int) (r int) {\n\tswitch x {\n\tcase 1:\n\t\tr = 10\n\tcase 2:\n\t\tr = 20\n\tdefault:\n\t\tr = 30\n\t}\n}\n", "proved"},
		{"with a value, wrong", "preserves true\nensures r == 10\nfunc f(x int) (r int) {\n\tswitch x {\n\tcase 1:\n\t\tr = 10\n\tdefault:\n\t\tr = 30\n\t}\n}\n", "f.gobra:4" + ensures},
		{"without a value", "preserves true\nensures r >= 0\nfunc f(x int) (r int) {\n\tswitch {\n\tcase x < 0:\n\t\treturn 0 - x\n\tcase x > 100, x > 50:\n\t\treturn 50\n\t}\n\treturn x\n}\n", "proved"},
		{"the default is last wherever it stands", "preserves true\nfunc f() {\n\tr := 0\n\tswitch 1 {\n\tdefault:\n\t\tr = 1\n\tcase 1:\n\t\tr = 2\n\t}\n\tassert r == 2\n}\n", "proved"},
		{"no case and no default", "preserves true\nfunc f(x int) {\n\tr := 0\n\tswitch x {\n\tcase 1:\n\t\tr = 1\n\t}\n\tassert r == 0\n}\n", "f.gobra:10" + assertion},
		{"a constant twice, the first counts", "preserves true\nfunc f() {\n\tr := 0\n\tswitch 0 {\n\tcase 0:\n\t\tr = 1\n\tcase 0:\n\t\tr = 2\n\t}\n\tassert r == 1\n}\n", "proved"},
		{"an initializer", "preserves true\nfunc f(x int) {\n\tr := 0\n\tswitch y := x + 1; y {\n\tcase 5:\n\t\tr = y\n\t}\n\tassert x == 4 ==> r == 5\n}\n", "proved"},
		{"an initializer that changes the value", "preserves true\nfunc f(x int) {\n\ty := x\n\tr := 0\n\tswitch y++; y {\n\tcase 5:\n\t\tr = 1\n\t}\n\tassert x == 4 ==> r == 1\n}\n", "proved"},
		{"a name of the initializer ends with the switch", "preserves true\nfunc f(x int) {\n\tswitch y := x; y {\n\t}\n\tassert y == 1\n}\n", "f.gobra:7 type_error"},
		// Gobra evaluates the value before the initializer as well (Desugar.scala:1820 and :1837).
		{"a value that can fail, after an initializer", "preserves true\nrequires s >= 0\nfunc f(s int) {\n\tx := 0\n\tswitch x = s + 1; 10 / x {\n\t}\n}\n", "undecided"},
		{"the value is read once", "preserves true\nfunc f(x int) {\n\ty := x\n\tswitch y {\n\tcase 1:\n\t\ty = 2\n\tcase 2:\n\t\ty = 3\n\t}\n\tassert x == 1 ==> y == 2\n}\n", "proved"},
		{"a call in the value", next + "preserves true\nfunc f() {\n\tr := 0\n\tswitch next(1) {\n\tcase 2:\n\t\tr = 1\n\t}\n\tassert r == 1\n}\n", "proved"},
		{"requires of a call in the value", next + "preserves true\nfunc f() {\n\tswitch next(0) {\n\t}\n}\n", "f.gobra:11" + requires},
		{"a call in a case", next + "preserves true\nfunc f(x int) {\n\tswitch x {\n\tcase next(1):\n\t}\n}\n", "undecided"},
		{"a case that is not reached has to have no value", "preserves true\nfunc f(a [2]int, i int) {\n\tswitch {\n\tcase i < 0 || i > 1:\n\tcase a[i] == 0:\n\t}\n}\n", "undecided|proved"},
		{"a case without a value", "preserves true\nfunc f(a [2]int, i int) {\n\tswitch {\n\tcase a[i] == 0:\n\t}\n}\n", "!proved"},
		{"a loop around it forgets", "preserves true\nfunc f(n int) {\n\ty := 0\n\tinvariant true\n\tfor i := 0; i < n; i++ {\n\t\tswitch i {\n\t\tcase 3:\n\t\t\ty = 1\n\t\t}\n\t}\n\tassert y == 0\n}\n", "f.gobra:13" + assertion},
		{"continue in a loop around it", "preserves true\nfunc f(n int) {\n\ts := 0\n\tinvariant s == 0\n\tfor i := 0; i < n; i++ {\n\t\tswitch i {\n\t\tcase 3:\n\t\t\tcontinue\n\t\t}\n\t\ts = 0\n\t}\n\tassert s == 0\n}\n", "proved"},
		{"a break that Go gives the switch", "preserves true\nfunc f(n int) {\n\tfor {\n\t\tswitch n {\n\t\tcase 3:\n\t\t\tbreak\n\t\t}\n\t}\n}\n", "undecided"},
		{"such a break without a loop", "preserves true\nfunc f(n int) {\n\tswitch n {\n\tcase 3:\n\t\tbreak\n\t}\n}\n", "undecided"},
		{"a break to the label of the switch", "preserves true\nfunc f(n int) {\nL:\n\tswitch n {\n\tcase 3:\n\t\tbreak L\n\t}\n}\n", "undecided"},
		{"a break to the label of the loop", "preserves true\nfunc f(n int) {\nL:\n\tfor {\n\t\tswitch n {\n\t\tcase 3:\n\t\t\tbreak L\n\t\t}\n\t}\n\tassert n == 3\n}\n", "proved"},
		{"fallthrough", "preserves true\nfunc f(n int) {\n\tswitch n {\n\tcase 3:\n\t\tfallthrough\n\tcase 4:\n\t}\n}\n", "!proved"},
		{"the measure of the function", "requires n >= 0\npreserves true\ndecreases n\nfunc f(n int) {\n\tswitch n {\n\tcase 0:\n\tdefault:\n\t\tf(n - 1)\n\t}\n}\n", "proved"},
		{"two defaults", "preserves true\nfunc f(n int) {\n\tswitch n {\n\tdefault:\n\tcase 1:\n\tdefault:\n\t}\n}\n", "f.gobra:5 type_error"},
		{"a case of another type", "preserves true\nfunc f(n int) {\n\tswitch n {\n\tcase 1:\n\tcase true:\n\t}\n}\n", "f.gobra:7 type_error"},
		{"a condition without a value to compare", "preserves true\nfunc f(n int) {\n\tswitch {\n\tcase n:\n\t}\n}\n", "f.gobra:6 type_error"},
		{"a value that cannot be compared", "preserves true\nfunc f(s []int) {\n\tswitch s {\n\t}\n}\n", "f.gobra:5 type_error"},
		{"a pointer and nil", "preserves true\nfunc f(p *int) {\n\tr := 0\n\tswitch p {\n\tcase nil:\n\t\tr = 1\n\t}\n\tassert p == nil ==> r == 1\n}\n", "undecided"}, // Gobra stops: Enclosing.scala:233
		{"an interface and nil", "preserves true\nfunc f(y interface{}) {\n\tr := 0\n\tswitch y {\n\tcase nil:\n\t\tr = 1\n\t}\n\tassert y == nil ==> r == 1\n}\n", "undecided"},
		{"nil in the case of a number", "preserves true\nfunc f(n int) {\n\tswitch n {\n\tcase nil:\n\t}\n}\n", "f.gobra:6 type_error"},
		{"two values that may not be comparable", "preserves true\nfunc f(x interface{}, y interface{}) {\n\tswitch x {\n\tcase y:\n\t}\n}\n", "f.gobra:6 comparison_error:incomparable_error"},
		{"a call with two results", "func two() (a interface{}, b int)\n\npreserves true\nfunc f() {\n\tswitch two() {\n\t}\n}\n", "f.gobra:7 type_error"},
		{"a call without a result", "func none()\n\npreserves true\nfunc f() {\n\tswitch none() {\n\t}\n}\n", "f.gobra:7 type_error"},
		{"ghost", "preserves true\nfunc f(ghost n int) {\n\tswitch n {\n\tcase 1:\n\t}\n}\n", "f.gobra:5 type_error"},
		{"a ghost case", "preserves true\nfunc f(x int, ghost n int) {\n\tswitch x {\n\tcase n:\n\t}\n}\n", "f.gobra:5 type_error"},
	})
}

func TestFlowTypeSwitch(t *testing.T) {
	const (
		assertion = " assert_error:assertion_error"
		ensures   = " postcondition_error:assertion_error"
	)
	flowTable(t, [][3]string{
		{"the type decides", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = n\n\tswitch y.(type) {\n\tcase bool:\n\t\tk = 1\n\tcase int:\n\t\tk = 2\n\tdefault:\n\t\tk = 3\n\t}\n\tassert k == 2\n}\n", "proved"},
		{"the type decides, wrong", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = n\n\tswitch y.(type) {\n\tcase int:\n\t\tk = 2\n\t}\n\tassert k == 0\n}\n", "f.gobra:11" + assertion},
		{"the default is last wherever it stands", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = n\n\tswitch y.(type) {\n\tdefault:\n\t\tk = 1\n\tcase int:\n\t\tk = 2\n\t}\n\tassert k == 2\n}\n", "proved"},
		{"the first case counts", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = n\n\tswitch y.(type) {\n\tcase bool, int:\n\t\tk = 1\n\tcase int:\n\t\tk = 2\n\t}\n\tassert k == 1\n}\n", "proved"},
		{"nil", "preserves true\nfunc f() {\n\tk := 0\n\tvar y interface{} = nil\n\tswitch y.(type) {\n\tcase int:\n\t\tk = 1\n\tcase nil:\n\t\tk = 2\n\t}\n\tassert k == 2\n}\n", "proved"},
		{"nil is not a value of a type", "preserves true\nfunc f(p *int) {\n\tk := 0\n\tvar y interface{} = p\n\tswitch y.(type) {\n\tcase nil:\n\t\tk = 1\n\t}\n\tassert k == 0\n}\n", "undecided|proved"},
		{"any value", "preserves true\nfunc f(y interface{}) {\n\tk := 0\n\tswitch y.(type) {\n\tcase int:\n\t\tk = 1\n\t}\n\tassert k == 1\n}\n", "f.gobra:10" + assertion},
		{"the variable has the type of the case", "preserves true\nensures typeOf(y) == type[int] ==> r == y.(int)\nfunc f(y interface{}) (r int) {\n\tswitch i := y.(type) {\n\tcase int:\n\t\treturn i\n\t}\n\treturn 0\n}\n", "undecided|proved"},
		{"its value", "preserves true\nfunc f(n int) {\n\tvar y interface{} = n\n\tswitch i := y.(type) {\n\tcase int:\n\t\tassert i == n\n\t\tassert i == n + 1\n\t}\n}\n", "f.gobra:9" + assertion},
		{"another value in each case", "preserves true\nfunc f(y interface{}) {\n\tswitch i := y.(type) {\n\tcase int:\n\t\tj := i + 1\n\tcase bool:\n\t\tif i {\n\t\t}\n\t}\n}\n", "proved"},
		{"several types, the variable keeps its type", "preserves true\nfunc f(y interface{}) {\n\tswitch i := y.(type) {\n\tcase int, bool:\n\t\tassert i == y\n\t}\n}\n", "!f.gobra:7 type_error"},
		{"several types, no sum", "preserves true\nfunc f(y interface{}) {\n\tswitch i := y.(type) {\n\tcase int, bool:\n\t\tj := i + 1\n\t}\n}\n", "undecided|f.gobra:7 type_error"},
		{"nil keeps the type", "preserves true\nfunc f(y interface{}) {\n\tswitch i := y.(type) {\n\tcase nil:\n\t\tassert i == nil\n\t}\n}\n", "proved"},
		// Gobra has no value for the variable in the default (Desugar.scala:1915).
		{"the variable in the default", "preserves true\nfunc f(y interface{}) {\n\tswitch i := y.(type) {\n\tdefault:\n\t\tassert i == y\n\t}\n}\n", "undecided"},
		{"the variable is not used in the default", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = n\n\tswitch i := y.(type) {\n\tcase bool:\n\tdefault:\n\t\tk = 1\n\t}\n\tassert k == 1\n}\n", "proved"},
		{"the variable hides another", "preserves true\nfunc f(n int, i bool) {\n\tvar y interface{} = n\n\tswitch i := y.(type) {\n\tcase int:\n\t\tassert i == n\n\t}\n\tif i {\n\t}\n}\n", "proved"},
		{"the variable is its operand", "preserves true\nfunc f(n int) {\n\tvar y interface{} = n\n\tswitch y := y.(type) {\n\tcase int:\n\t\tassert y == n\n\t}\n}\n", "proved"},
		{"the operand is read once", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = n\n\tswitch y.(type) {\n\tcase int:\n\t\ty = true\n\t\tk = 1\n\tcase bool:\n\t\tk = 2\n\t}\n\tassert k == 1\n}\n", "undecided|proved"},
		{"an initializer", "preserves true\nfunc f(n int) {\n\tk := 0\n\tvar y interface{} = nil\n\tswitch y = n; y.(type) {\n\tcase int:\n\t\tk = 1\n\t}\n\tassert k == 1\n}\n", "proved"},
		{"an interface as a case", "preserves true\nfunc f(y interface{}) {\n\tswitch y.(type) {\n\tcase interface{}:\n\t}\n}\n", "undecided"},
		{"a loop around it forgets", "preserves true\nfunc f(n int, y interface{}) {\n\tk := 0\n\tinvariant true\n\tfor i := 0; i < n; i++ {\n\t\tswitch y.(type) {\n\t\tcase int:\n\t\t\tk = 1\n\t\t}\n\t}\n\tassert k == 0\n}\n", "f.gobra:13" + assertion},
		{"a break that Go gives the switch", "preserves true\nfunc f(y interface{}) {\n\tfor {\n\t\tswitch y.(type) {\n\t\tcase int:\n\t\t\tbreak\n\t\t}\n\t}\n}\n", "undecided"},
		{"a return", "preserves true\nensures r == 1\nfunc f(y interface{}) (r int) {\n\tswitch y.(type) {\n\tcase int:\n\t\treturn 1\n\tdefault:\n\t\treturn 2\n\t}\n}\n", "f.gobra:4" + ensures},
		{"two defaults", "preserves true\nfunc f(y interface{}) {\n\tswitch y.(type) {\n\tdefault:\n\t\treturn\n\tdefault:\n\t\treturn\n\t}\n}\n", "f.gobra:5 type_error"},
		{"a call with two results", "func two() (a interface{}, b int)\n\npreserves true\nfunc f() {\n\tswitch two().(type) {\n\tcase int:\n\t}\n}\n", "f.gobra:7 type_error"},
		{"a call without a result", "func none()\n\npreserves true\nfunc f() {\n\tswitch none().(type) {\n\tcase int:\n\t}\n}\n", "f.gobra:7 type_error"},
		{"such a call and a variable", "func two() (a interface{}, b int)\n\npreserves true\nfunc f() {\n\tswitch i := two().(type) {\n\tcase int, bool:\n\t\tj := i\n\t}\n}\n", "undecided"},
		{"no interface", "preserves true\nfunc f(y int) {\n\tswitch y.(type) {\n\tcase int:\n\t}\n}\n", "f.gobra:5 type_error"},
		{"a type that cannot be in it", "preserves true\nfunc f(y interface{ m() }) {\n\tswitch y.(type) {\n\tcase nil:\n\tcase int:\n\t}\n}\n", "f.gobra:7 type_error"},
		{"a value as a case", "preserves true\nfunc f(y interface{}) {\n\tswitch y.(type) {\n\tcase 5:\n\t}\n}\n", "!proved"},
		{"ghost", "preserves true\nfunc f(ghost y interface{}) {\n\tswitch y.(type) {\n\tcase int:\n\t}\n}\n", "f.gobra:5 type_error"},
		{"a type of an implementation needs its proof", "type I interface {\n\tensures r >= 1\n\tm() (r int)\n}\n\ntype T int\n\nensures r == 0\nfunc (t T) m() (r int) {\n\treturn 0\n}\n\npreserves true\nfunc f(y I) {\n\tswitch y.(type) {\n\tcase T:\n\t}\n}\n", "!proved"},
	})
}
