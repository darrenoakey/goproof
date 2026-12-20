package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// copyFixture copies testdata/namedint/<name> to a fresh directory and locks
// its spec, so every run starts from the committed fixture bytes.
func copyFixture(t *testing.T, name string) string {
	t.Helper()
	src := filepath.Join("testdata", "namedint", name)
	dst := filepath.Join(t.TempDir(), name)
	if err := os.MkdirAll(dst, 0o755); err != nil {
		t.Fatal(err)
	}
	entries, err := os.ReadDir(src)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		data, err := os.ReadFile(filepath.Join(src, e.Name()))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dst, e.Name()), data, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	var out bytes.Buffer
	if code := run([]string{"lock", "-dir", dst}, &out, &out); code != 0 {
		t.Fatalf("lock %s: %d %s", name, code, out.String())
	}
	return dst
}

func target() Target { return Target{GOOS: runtime.GOOS, GOARCH: runtime.GOARCH} }

func stageBoth(t *testing.T, dir, fn string) (plain, guarded map[string][]byte, guards int, err error) {
	t.Helper()
	src, lerr := LoadSource(dir, target())
	if lerr != nil {
		t.Fatal(lerr)
	}
	m, lerr := LoadManifest(filepath.Join(dir, "goproof.spec.json"))
	if lerr != nil {
		t.Fatal(lerr)
	}
	ty, lerr := TypeCheck(src, target())
	if lerr != nil {
		t.Fatal(lerr)
	}
	plain, _, perr := StageObligation(src, m, fn, nil)
	if perr != nil {
		t.Fatal(perr)
	}
	guarded, guards, err = StageObligation(src, m, fn, ty)
	return plain, guarded, guards, err
}

func TestNamedIntRewriteTextIsExactAndLinePreserving(t *testing.T) {
	t.Parallel()
	dir := copyFixture(t, "missing")
	cases := map[string][2]string{
		"DurMul":       {"return s * 3", "return time.Duration(int64(s) * int64(3))"},
		"OpAssign":     {"\ts *= 3\n", "\ts = time.Duration(int64(s) * int64(3))\n"},
		"Inc":          {"\ts++\n", "\ts = D(int64(s) + 1)\n"},
		"Neg":          {"return -s", "return D(-int64(s))"},
		"Shl":          {"return s << 3", "return D(int64(s) << (3))"},
		"NarrowNamed":  {"return U8(s)", "return U8(uint8(s))"},
		"NamedToNamed": {"return U8(s)", "return U8(uint8(int64(s)))"},
		"NamedToBasic": {"return int32(s)", "return int32(int64(s))"},
		"AliasMul":     {"return s * 3", "return time.Duration(int64(s) * int64(3))"},
	}
	for fn, want := range cases {
		plain, guarded, guards, err := stageBoth(t, dir, fn)
		if err != nil {
			t.Fatalf("%s: %v", fn, err)
		}
		p, g := string(plain["ops.go"]), string(guarded["ops.go"])
		if guards != 1 || !strings.Contains(p, want[0]) || !strings.Contains(g, want[1]) {
			t.Errorf("%s: guards=%d, want %q rewritten to %q", fn, guards, want[0], want[1])
		}
		if strings.Count(p, "\n") != strings.Count(g, "\n") {
			t.Errorf("%s: rewrite changed the line count", fn)
		}
	}
	// Only the target body is rewritten: DurMul's guarded staging leaves no
	// other function body behind to touch.
	_, guarded, _, _ := stageBoth(t, dir, "DurMul")
	if strings.Count(string(guarded["ops.go"]), "int64(") != 2 {
		t.Errorf("rewrite leaked outside the target:\n%s", guarded["ops.go"])
	}
}

func TestNamedIntControlsAreNotRewritten(t *testing.T) {
	t.Parallel()
	dir := copyFixture(t, "controls")
	for _, fn := range []string{"Compare", "Const", "SameWidth", "Widen", "GhostOnly", "IntOnly", "CallsGuarded"} {
		plain, guarded, guards, err := stageBoth(t, dir, fn)
		if err != nil || guards != 0 || !bytes.Equal(plain["ctl.go"], guarded["ctl.go"]) {
			t.Errorf("%s: err=%v guards=%d; staged bytes must be identical to the unguarded staging", fn, err, guards)
		}
	}
	_, _, guards, err := stageBoth(t, dir, "GuardedSafe")
	if err != nil || guards != 1 {
		t.Errorf("GuardedSafe: err=%v guards=%d, want exactly one guard", err, guards)
	}
}

func TestNamedIntRefusesUnguardableShapesBeforeProving(t *testing.T) {
	t.Parallel()
	home, dir, cache := testHome(t), copyFixture(t, "refuse"), t.TempDir()
	o := goproof(t, "check", "-dir", dir, "-home", home, "-cache", cache)
	if o.code != 1 {
		t.Fatalf("refusals must fail enforce mode, got %d", o.code)
	}
	wantReason := map[string]string{
		"R-IMPURE-LHS": "not a side-effect-free",
		"R-FLOAT":      "from non-integer",
		"R-SHADOWED":   "int64 is shadowed",
	}
	for id, frag := range wantReason {
		r := o.result(t, id)
		if r.Status != "error" || !strings.Contains(r.Reason, "named-int: refused") || !strings.Contains(r.Reason, frag) || r.Cache == "hit" {
			t.Errorf("%s: %+v", id, r)
		}
	}
	if r := o.result(t, "R-FIRST"); r.Status != "proved" {
		t.Errorf("an unaffected obligation in the same package must still prove: %+v", r)
	}
	entries, _ := os.ReadDir(cache)
	if len(entries) != 1 {
		t.Fatalf("only R-FIRST may be cached, found %d entries", len(entries))
	}
}

func TestNamedIntMissingGuardsAreAllCaught(t *testing.T) {
	t.Parallel()
	home, dir := testHome(t), copyFixture(t, "missing")
	o := goproof(t, "check", "-dir", dir, "-home", home, "-package-timeout", "150s", "-deadline", "280s")
	if o.code != 1 || len(o.report.Results) != 12 {
		t.Fatalf("code=%d results=%d", o.code, len(o.report.Results))
	}
	for _, r := range o.report.Results {
		joined := strings.Join(r.Messages, " ")
		if r.Status != "not-proved" || !strings.Contains(joined, "overflow") {
			t.Errorf("%s (%s): want not-proved with an overflow message, got %s %q %v", r.ID, r.Func, r.Status, r.Reason, r.Messages)
		}
		wantGuards := 1
		if r.ID == "M-I64-CONTROL" {
			wantGuards = 0 // Gobra checks the basic type natively
		}
		if r.NamedIntGuards != wantGuards {
			t.Errorf("%s: guards=%d want %d", r.ID, r.NamedIntGuards, wantGuards)
		}
	}
}

func TestNamedIntBrokenTimeoutFailsFixedProves(t *testing.T) {
	t.Parallel()
	home, cache := testHome(t), t.TempDir()
	orig := goproof(t, "check", "-dir", copyFixture(t, "timeout-broken"), "-home", home, "-cache", cache)
	for _, id := range []string{"TIMEOUT"} {
		r := orig.result(t, id)
		if r.Status != "not-proved" || !strings.Contains(strings.Join(r.Messages, " "), "overflow") || r.NamedIntGuards == 0 {
			t.Errorf("original %s must be caught by the guard: %+v", id, r)
		}
	}
	fixedDir := copyFixture(t, "timeout-fixed")
	fixed := goproof(t, "check", "-dir", fixedDir, "-home", home, "-cache", cache)
	if fixed.code != 0 || fixed.report.Verdict != "proved" {
		t.Fatalf("fixed must prove: code=%d verdict=%s", fixed.code, fixed.report.Verdict)
	}
	for _, r := range fixed.report.Results {
		if r.NamedIntGuards == 0 {
			t.Errorf("%s proved without any guard", r.ID)
		}
	}
	// Every cache entry is v2; a v1 entry under the same key is never reused.
	entries, _ := os.ReadDir(cache)
	if len(entries) != 1 {
		t.Fatalf("want 1 cache entry (fixed only), got %d", len(entries))
	}
	for _, e := range entries {
		p := filepath.Join(cache, e.Name())
		data, _ := os.ReadFile(p)
		var ce cacheEntry
		if json.Unmarshal(data, &ce) != nil || ce.Schema != "goproof-cache-v2" {
			t.Fatalf("entry %s: %s", e.Name(), data)
		}
		ce.Schema = "goproof-cache-v1"
		data, _ = json.Marshal(ce)
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	again := goproof(t, "check", "-dir", fixedDir, "-home", home, "-cache", cache)
	if again.report.Timing.CacheHits != 0 || again.report.Verdict != "proved" {
		t.Fatalf("v1 entries must not be reused: %+v", again.report.Timing)
	}
}

func TestUncheckedPassNeverSatisfiesGuardedCheck(t *testing.T) {
	t.Parallel()
	home, dir, cache := testHome(t), copyFixture(t, "timeout-positive-only"), t.TempDir()
	// With overflow checking off, the original "proves" (Gobra's unbounded
	// integers): exactly the pre-guard behaviour.
	off := goproof(t, "check", "-dir", dir, "-home", home, "-cache", cache, "-overflow=false")
	if off.report.Verdict != "proved" {
		t.Fatalf("control: -overflow=false should pass the original, got %s", off.report.Verdict)
	}
	on := goproof(t, "check", "-dir", dir, "-home", home, "-cache", cache)
	if on.report.Timing.CacheHits != 0 || on.report.Verdict != "not-proved" || on.code != 1 {
		t.Fatalf("an unchecked pass was reused or the guard missed: hits=%d verdict=%s code=%d",
			on.report.Timing.CacheHits, on.report.Verdict, on.code)
	}
}
