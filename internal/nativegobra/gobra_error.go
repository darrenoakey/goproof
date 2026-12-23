package nativegobra

import (
	"strings"

	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// gobraErrors maps exact failure reasons of the raw lanes
// to Gobra's. A reason missing here matches nothing.
var gobraErrors = map[string]string{
	"assertion: record field read requires positive permission":  "assert_error:permission_error",
	"assignment: record field read requires positive permission": "assignment_error:permission_error",
	"record field write requires full permission":                "assignment_error:permission_error",
	"contract is not well-formed: division by zero":              "contract_not_well_formed:division_by_zero",
	"contract is not well-formed: negative permission":           "contract_not_well_formed:negative_permission_error",
	"heap read needs positive permission":                        "assignment_error:permission_error",
	"heap write needs full permission":                           "assignment_error:permission_error",
	"permission postcondition acc exceeds held permission":       "postcondition_error:permission_error",
	"loop invariant is not established":                          "invariant_establishment_error:assertion_error",
	"loop invariant is not preserved":                            "invariant_preservation_error:assertion_error",
	"loop measure may not decrease":                              "loop_termination_error",
	"loop function postcondition":                                "postcondition_error:assertion_error",
	"slice contract is not well-formed: permission":              "contract_not_well_formed:permission_error",
	"slice invariant is not well-formed: permission":             "invariant_not_well_formed:permission_error",
	"slice invariant is not established":                         "invariant_establishment_error:assertion_error",
	"slice invariant is not established: permission":             "invariant_establishment_error:permission_error",
	"slice invariant is not preserved":                           "invariant_preservation_error:assertion_error",
	"slice invariant is not preserved: permission":               "invariant_preservation_error:permission_error",
	"slice access needs permission":                              "assignment_error:permission_error",
	"slice assertion: permission":                                "assert_error:permission_error",
	"slice call precondition":                                    "precondition_error:assertion_error",
	"slice call precondition: permission":                        "precondition_error:permission_error",
	"slice postcondition":                                        "postcondition_error:assertion_error",
	"slice postcondition: permission":                            "postcondition_error:permission_error",
	"permission postcondition":                                   "postcondition_error:assertion_error",
	"package call precondition":                                  "precondition_error:assertion_error",
	"main function precondition":                                 "main_pre_error:assertion_error",
}

// GobraError is the id Gobra gives the failure that o reports, or "" if there is
// no known one. An abstract model counts only if it refutes the obligation that
// Gobra checks, which starts from any state a loop's invariants allow; it need
// not be an execution. Every other abstract model decides nothing.
func GobraError(o Outcome) string {
	if id, ok := front.GobraID(o.Reason); ok {
		if o.Status == "counterexample" || o.Status == "abstract-counterexample" && o.AbstractModelKind == loopStateModel {
			return id
		}
		return ""
	}
	plain := len(o.Parameters) == 0 && len(o.AbstractModel) != 0
	switch {
	case o.Status == "abstract-counterexample":
		switch o.AbstractModelKind {
		case sliceLoopModel, loopStateModel:
			// The model is empty if the failing point mentions no variable.
			if o.Reason != "assertion" {
				return gobraErrors[o.Reason]
			}
		case "gobra-array-search-exit":
			if !plain || o.Callee != "" || len(o.AbstractModel) < 3 {
				return ""
			}
		case "gobra-checked-loop-head":
			if !plain || o.Callee != "" || !strings.HasPrefix(o.Reason, "integer overflow:") {
				return ""
			}
			for _, p := range o.AbstractModel {
				if strings.Contains(p.Name, "#") && p.Value != "" {
					return "integer_overflow_error"
				}
			}
			return ""
		}
		if o.Reason != "assertion" {
			return ""
		}
	case o.Status != "counterexample":
		return ""
	case o.AbstractModelKind == "heap-mathematical" || o.AbstractModelKind == "mathematical":
		if id := gobraErrors[o.Reason]; id != "" {
			return id
		}
		if o.Reason == "raw array assignment: index exceeds length" && o.AbstractModelKind == "mathematical" && plain {
			return "assignment_error:seq_index_exceeds_length_error"
		}
	}
	switch {
	case o.Callee != "":
		return "precondition_error"
	case o.Reason == "shift count may be negative":
		return "shift_precondition_error"
	case o.Reason == "assertion":
		return "assert_error:assertion_error"
	case strings.HasPrefix(o.Reason, "integer overflow:"), strings.HasPrefix(o.Reason, "heap integer overflow:"):
		return "integer_overflow_error"
	}
	return ""
}
