// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Sources: Silicon src/test/scala/SiliconTests.scala
//          Silver src/test/scala/{SilSuite,AnnotationBasedTestSuite,TestAnnotationParser}.scala
//
// SCOPE: explicitly pinned Silver and Silicon fixtures, in bounded shards. This is
// not the complete Silicon suite: there is no discovery, tagging or cancellation. ExpectedOutput
// is the only supported annotation; any other annotation fails rather than skipping a test.
//
// The comparison is stricter than Silver's OutputMatcher: actual errors and annotations must correspond one to
// one, both ID components must be equal, and the file must agree for every kind of source position. As
// upstream, an annotation determines a line but no column.
//
// Paths are given by flags. There are no defaults, and missing or invalid values fail rather than skip:
//
//	go test ./silicon -run '^TestUpstreamCoreFixtures$' -count=1 -timeout 1300s -v \
//	    -viper.fixture-root=/abs/silver/src/test/resources/all/basic \
//	    -viper.z3-exe=/abs/bin/z3 \
//	    -viper.prover=Z3 -viper.shard=basic-01  # or Z3-API; focused is the default shard

package silicon_test

import (
	"crypto/sha1"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	"gobra-direct/viper/silver"
)

var (
	upstreamFixtureRoot = flag.String("viper.fixture-root", "",
		"absolute path of the pinned Silver directory src/test/resources/all/basic (required)")
	upstreamZ3Exe = flag.String("viper.z3-exe", "",
		"absolute path of the stock Z3 executable (required)")
	upstreamProver = flag.String("viper.prover", silicon.Z3ProverStdIOObj.Name(),
		"prover to test: Z3 (stdio) or Z3-API")
	upstreamShard = flag.String("viper.shard", "focused", "pinned shard: focused, basic-01 or core-02")
)

// upstreamOutput is an expected or actual output: a full error ID at a line of the fixture.
type upstreamOutput struct {
	line int
	id   string
}

func (o upstreamOutput) String() string { return fmt.Sprintf("line %d: %s", o.line, o.id) }

type upstreamFixture struct {
	name string
	blob string // git blob ID at Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74 or Silicon f6a8ac73dcfdd3bf47bf8672d30bbeedee2f8f5f
	want []upstreamOutput
}

// Expectations are read from original annotations. want independently ensures
// the annotation reader did not overlook or misplace any pinned expectation.
var upstreamShards = map[string][]upstreamFixture{
	"focused": {
		{"assert.vpr", "4c758cfc57b56e4374c5f48fe88c4396f5fc5d34", nil},
		{"fold.vpr", "6a76048c8ba0e2592d897511eb5e9d64e97928f9", []upstreamOutput{
			{18, "assert.failed:assertion.false"},
			{26, "fold.failed:assertion.false"},
			{34, "unfold.failed:insufficient.permission"},
		}},
	},
	"basic-01": {
		{"arithmetic.vpr", "b74ec48dd189eae6c983e0220ef45567ae010e34", []upstreamOutput{
			{19, "assignment.failed:division.by.zero"},
			{26, "assignment.failed:division.by.zero"},
			{33, "assignment.failed:division.by.zero"},
			{39, "assert.failed:assertion.false"},
			{46, "assert.failed:assertion.false"},
			{61, "assert.failed:assertion.false"},
			{68, "assignment.failed:division.by.zero"},
		}},
		{"comparisons.vpr", "b9212061b1d1ced8699188c3740e7876efae9710", []upstreamOutput{
			{11, "assert.failed:assertion.false"},
			{21, "assert.failed:assertion.false"},
			{29, "assert.failed:assertion.false"},
			{38, "assert.failed:assertion.false"},
		}},
		{"func.vpr", "047d65173ae62f56d0abd2c90efe37c37a57b06c", nil},
		{"heap.vpr", "828a61a097ec25894b32d6e76b1e72d4aa831498", []upstreamOutput{
			{14, "assert.failed:assertion.false"},
			{32, "assert.failed:assertion.false"},
		}},
		{"inex.vpr", "5ee3551ffac5a1f85d74d3713c6524625acf1911", []upstreamOutput{
			{17, "assignment.failed:insufficient.permission"},
			{30, "postcondition.violated:assertion.false"},
		}},
		{"let.vpr", "f960a7ef6e2843130210942ea99edbb759a2c844", nil},
	},
	// Paths are relative to a directory with the src/test/resources of both pinned checkouts, as silver/ and silicon/.
	"core-02": {
		{"silver/all/functions/unfolding.vpr", "adccf7e7fb5a66132b2a40e8cf113617a2409ef9", []upstreamOutput{
			{65, "assert.failed:assertion.false"},
			{101, "assert.failed:assertion.false"},
		}},
		{"silver/all/maps/regressions1.vpr", "7b1cad89e51574a50999040c617ff01e6064314f", []upstreamOutput{
			{10, "assert.failed:insufficient.permission"},
			{17, "assert.failed:assertion.false"},
			{25, "assert.failed:assertion.false"},
			{33, "assert.failed:assertion.false"},
			{41, "assert.failed:assertion.false"},
		}},
		{"silver/all/multisets/multisets.vpr", "38e33e0c7f5306396ae3012eb3549aa90f32f29b", []upstreamOutput{
			{11, "assert.failed:assertion.false"},
			{41, "assert.failed:assertion.false"},
			{55, "assert.failed:assertion.false"},
			{73, "assert.failed:assertion.false"},
			{102, "assert.failed:assertion.false"},
			{111, "assert.failed:assertion.false"},
		}},
		{"silver/all/permission_introspection/forpermFields.vpr", "e10b03ecc735468e87a2e6480a1f8ed1c66f6e91", []upstreamOutput{
			{49, "assert.failed:insufficient.permission"},
			{59, "assert.failed:insufficient.permission"},
			{77, "assert.failed:assertion.false"},
		}},
		{"silver/all/predicates/unfolding.vpr", "ca9fb634f1f0fe6b1deee45945135f672b7328b5", []upstreamOutput{
			{16, "not.wellformed:insufficient.permission"},
			{39, "not.wellformed:insufficient.permission"},
			{72, "not.wellformed:insufficient.permission"},
			{82, "postcondition.violated:assertion.false"},
		}},
		{"silver/examples/binary-search/binary-search-array.vpr", "26874e78ac42fe9a01da0e65d89b94c42cb36992", nil},
		{"silver/quantifiedcombinations/functions.vpr", "a7955498a8633018e7b6b1f430253a3f9d728b73", nil},
		{"silver/quantifiedcombinations/multiple_quantifiers.vpr", "be91310222fa515cefa022a931d56305a795bc85", []upstreamOutput{
			{43, "exhale.failed:insufficient.permission"},
			{152, "unfold.failed:insufficient.permission"},
		}},
		{"silver/quantifiedpermissions/misc/unbounded.vpr", "8132103ca5d0f6f9db0f8216dd8847537ad911fe", []upstreamOutput{
			{32, "assert.failed:assertion.false"},
			{52, "assert.failed:assertion.false"},
		}},
		{"silver/quantifiedpredicates/basic/functions1.vpr", "1fcd93c89312493740fd2ae7aff18480ce2fecf7", nil},
		{"silver/quantifiedpredicates/basic/permissions.vpr", "36c011dce957ad66c92a2bbdbe6d3b956717b38d", []upstreamOutput{
			{23, "call.precondition:insufficient.permission"},
			{38, "call.precondition:insufficient.permission"},
			{45, "assert.failed:assertion.false"},
			{55, "assert.failed:assertion.false"},
			{65, "assert.failed:assertion.false"},
			{75, "assert.failed:assertion.false"},
			{85, "assert.failed:assertion.false"},
		}},
		{"silver/refute/simple.vpr", "e7426f94f0d502d6ee102f115fec401053400b7b", []upstreamOutput{
			{6, "refute.failed:refutation.true"},
			{9, "refute.failed:refutation.true"},
			{15, "refute.failed:refutation.true"},
		}},
		{"silver/termination/methods/loops/whileLoop.vpr", "bc5b3877adf76ece62788d6e8e2a4afc63390857", []upstreamOutput{
			{24, "termination.failed:tuple.false"},
			{40, "termination.failed:tuple.false"},
			{75, "termination.failed:tuple.false"},
			{115, "termination.failed:tuple.false"},
			{148, "termination.failed:termination.condition.false"},
			{165, "termination.failed:tuple.condition.false"},
		}},
		{"silver/wands/regression/conditionals1.vpr", "eba99a86b9c2b1b5f3d9d7b54867d41474ed9b1b", []upstreamOutput{
			{32, "assert.failed:insufficient.permission"},
			{44, "assert.failed:insufficient.permission"},
			{72, "assert.failed:insufficient.permission"},
			{86, "assert.failed:insufficient.permission"},
			{97, "assert.failed:insufficient.permission"},
			{118, "assert.failed:assertion.false"},
			{137, "assert.failed:assertion.false"},
		}},
		{"silicon/consistency/consistency.vpr", "5b3bd201f485f8b31829b87d807a2f5cb7b9b6c1", []upstreamOutput{
			{9, "internal:feature.unsupported"},
			{29, "internal:feature.unsupported"},
			{35, "internal:feature.unsupported"},
		}},
	},
}

func TestUpstreamCoreFixtures(t *testing.T) {
	root, z3 := *upstreamFixtureRoot, *upstreamZ3Exe
	if !filepath.IsAbs(root) {
		t.Fatalf("-viper.fixture-root must be given as an absolute path, got %q", root)
	}
	if !filepath.IsAbs(z3) {
		t.Fatalf("-viper.z3-exe must be given as an absolute path, got %q", z3)
	}
	if info, err := os.Stat(z3); err != nil {
		t.Fatalf("-viper.z3-exe: %v", err)
	} else if !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
		t.Fatalf("-viper.z3-exe: %s is not an executable file", z3)
	}
	prover := *upstreamProver
	if prover != silicon.Z3ProverStdIOObj.Name() && prover != silicon.Z3ProverAPIObj.Name() {
		t.Fatalf("-viper.prover must be %s or %s, got %q",
			silicon.Z3ProverStdIOObj.Name(), silicon.Z3ProverAPIObj.Name(), prover)
	}

	fixtures, ok := upstreamShards[*upstreamShard]
	if !ok {
		t.Fatalf("unknown -viper.shard %q", *upstreamShard)
	}
	t.Logf("shard %s, prover %s", *upstreamShard, prover)

	// Check all inputs before starting a prover.
	expected := make([][]upstreamOutput, len(fixtures))
	for i, fixture := range fixtures {
		content := readUpstreamFixture(t, filepath.Join(root, fixture.name), fixture.blob)
		outputs, err := parseUpstreamAnnotations(content)
		if err != nil {
			t.Fatalf("%s: %v", fixture.name, err)
		}
		if !slices.Equal(outputs, fixture.want) {
			t.Fatalf("%s: parsed annotations %v, but the pinned file has %v", fixture.name, outputs, fixture.want)
		}
		expected[i] = outputs
	}

	// SiliconTests passes a relative placeholder. Keep it in a test-owned
	// working directory so the ordinary readable-file validation still runs.
	dummy := silicon.SiliconObj.DummyInputFilename()
	t.Chdir(t.TempDir())
	if err := os.WriteFile(dummy, nil, 0o600); err != nil {
		t.Fatalf("create test input placeholder: %v", err)
	}

	// As in SiliconTests, one configured verifier is used for all real files.
	verifier := silicon.NewSilicon(silver.NoopReporter,
		[]rt.Tuple2[string, any]{rt.T2[string, any]("startedBy", "upstream_core_test.go")})
	verifier.ParseCommandLine([]string{
		"--timeout", "600", /* seconds */
		"--z3Exe", z3,
		"--prover", prover,
		"--tempDirectory", t.TempDir(),
		dummy,
	})
	if message, failed := verifier.Config().Error().Unpack(); failed {
		t.Fatalf("Silicon rejected its command line: %s", message)
	}
	if verifier.Config().Exit() {
		t.Fatal("Silicon's configuration asks to exit without verifying")
	}
	if actual := verifier.Config().Prover().Apply(); actual != prover {
		t.Fatalf("Silicon is configured with prover %q instead of %q", actual, prover)
	}
	t.Cleanup(verifier.Stop)
	verifier.Start()

	for i, fixture := range fixtures {
		t.Run(fixture.name, func(t *testing.T) {
			path := filepath.Join(root, fixture.name)
			actual := runUpstreamFixture(t, verifier, path)
			compareUpstreamOutputs(t, expected[i], actual)
			// The frontend reads the file itself, so make sure that it is still the pinned one.
			readUpstreamFixture(t, path, fixture.blob)
		})
	}
}

// readUpstreamFixture returns the content of a fixture, provided that it has the given git blob ID.
func readUpstreamFixture(t *testing.T, path, blob string) string {
	t.Helper()
	content, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("fixture: %v", err)
	}
	hash := sha1.New()
	fmt.Fprintf(hash, "blob %d\x00", len(content))
	hash.Write(content)
	if actual := fmt.Sprintf("%x", hash.Sum(nil)); actual != blob {
		t.Fatalf("fixture %s has git blob ID %s, but %s is pinned", path, actual, blob)
	}
	return string(content)
}

var upstreamExpectedOutput = regexp.MustCompile(`^ExpectedOutput\(([^:]+:[^:]+)\)$`)

// parseUpstreamAnnotations is TestAnnotationParser.parseAnnotations restricted to ExpectedOutput with a full ID:
// an annotation refers to the next line that is neither an annotation nor a comment.
func parseUpstreamAnnotations(content string) ([]upstreamOutput, error) {
	var outputs []upstreamOutput
	var pending []string
	for i, line := range strings.Split(content, "\n") {
		line = strings.TrimSpace(line)
		if annotation, ok := strings.CutPrefix(line, "//::"); ok {
			match := upstreamExpectedOutput.FindStringSubmatch(strings.TrimPrefix(annotation, " "))
			if match == nil || !strings.HasPrefix(annotation, " ") {
				return nil, fmt.Errorf("line %d: unsupported test annotation %q", i+1, line)
			}
			pending = append(pending, match[1])
		} else if !strings.HasPrefix(line, "//") {
			for _, id := range pending {
				outputs = append(outputs, upstreamOutput{i + 1, id})
			}
			pending = nil
		}
	}
	if len(pending) != 0 {
		return nil, fmt.Errorf("test annotations %v do not refer to any line", pending)
	}
	return outputs, nil
}

// runUpstreamFixture is SiliconTests.frontend followed by SilSuite's VerifierUnderTest.run.
func runUpstreamFixture(t *testing.T, verifier *silicon.Silicon, path string) []upstreamOutput {
	t.Helper()
	file := rt.NewPath(path)
	frontend := silicon.NewSiliconFrontend(silver.NoopReporter,
		silver.ViperStdOutLogger.Apply("SiliconFrontend", "INFO").Get())
	frontend.Init(verifier)
	frontend.Reset([]*rt.Path{file})
	for _, phase := range frontend.Phases() {
		phase.F()()
	}

	var errors []silver.AbstractError
	switch result := frontend.Result().(type) {
	case *silver.SuccessT:
		return nil
	case *silver.Failure:
		errors = result.Errors()
	default:
		t.Fatalf("unexpected verification result %T", result)
	}
	if len(errors) == 0 {
		t.Fatal("verification failed without reporting an error")
	}

	var outputs []upstreamOutput
	for _, e := range errors {
		if verificationError, ok := e.(silver.AbstractVerificationError); ok {
			e = verificationError.TransformedError()
		}
		var position silver.AbstractSourcePosition
		switch p := e.Pos().(type) {
		case *silver.SourcePosition:
			position = p
		case *silver.TranslatedPosition:
			position = p
		default:
			t.Errorf("error without source position (%T): [%s] %s", p, e.FullId(), e)
			continue
		}
		if !file.Equals(position.File()) {
			t.Errorf("error in file %v instead of %v: [%s] %s", position.File(), file, e.FullId(), e)
			continue
		}
		t.Logf("reported: [%s] %s", e.FullId(), e)
		outputs = append(outputs, upstreamOutput{position.Line(), e.FullId()})
	}
	return outputs
}

// compareUpstreamOutputs matches every actual output with exactly one annotation, irrespective of their order.
func compareUpstreamOutputs(t *testing.T, expected, actual []upstreamOutput) {
	t.Helper()
	missing := slices.Clone(expected)
	for _, output := range actual {
		if i := slices.Index(missing, output); i >= 0 {
			missing = slices.Delete(missing, i, i+1)
		} else {
			t.Errorf("unexpected output at %v", output)
		}
	}
	for _, output := range missing {
		t.Errorf("missing output at %v", output)
	}
}
