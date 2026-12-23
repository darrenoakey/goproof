#!/bin/sh
# Bounded, offline check of control flow in packages, Go block scoping and
# decision receipts. See docs/parity-packages/control/RECEIPTS.md.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$root"
control=docs/parity-packages/control
tmp=$(mktemp -d "${TMPDIR:-/tmp}/goproof-control.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
export GOWORK=off CGO_ENABLED=0 GOPROXY=off GOTOOLCHAIN=local GOMAXPROCS=2

run_tests() {
    cp go.mod "$tmp/native.mod"
    cp go.sum "$tmp/native.sum"
    go mod edit -replace "github.com/darrenoakey/goproof/solver=$root/solver" "$tmp/native.mod"
    timeout 300 nice -n 19 go test -modfile "$tmp/native.mod" -p 1 -count=1 -timeout 240s -v -run "$1" ./internal/nativegobra ./internal/nativegobra/front ./cmd/goproof-native
}

case "${1-}" in
    code)
        timeout 60 nice -n 19 python3 -I "$control/receipt_demo.py"
        run_tests '^(TestCanonicalDigestMatchesOracle|TestDecisionReceiptFailsClosed|TestPackageNamesFollowGoBlocks|TestDocumentedDivergences|TestControlFlowRowsDecideAsAnnotated|TestLoopRegressionRows|TestGeneratedPackageProgramsAgreeWithOracle|TestPinnedPackageRowsDecideAsAnnotated|TestPackageUndefinedCalleeIsATypeError|TestPackageConversionIsOutsideTheFragment|TestPackageWithARefusedFunctionIsNotProved|TestPackageVerdict|TestImportedPackageOfTheSameNameDoesNotStandIn|TestLinearFormsHaveExactTerms|TestAVariableHasOneValue|TestTermsSurviveInConditions|TestTermConditions|TestRefuteStatements|TestPartialQueries|TestIncompleteFunctionsMarkTheirQueries|TestRefuteMarksItsPoints|TestDefinitionsJoinTheirQueries|TestFunctionsOfOneNameAreUndecided|TestCallCyclesAreDecidedAsAWhole|TestReviewCyclesOfThreeFunctions|TestFlowControls|TestFlowImports|TestFlowPinned)$'
        ;;
    oracle)
        timeout 300 nice -n 19 python3 -I "$control/oracle/control_oracle.py" decide "$control/oracle/programs.json" "$control/oracle/decisions.json"
        run_tests '^TestControlProgramsAgreeWithOracle$'
        ;;
    *) printf 'usage: %s code|oracle\n' "$0" >&2; exit 2 ;;
esac
