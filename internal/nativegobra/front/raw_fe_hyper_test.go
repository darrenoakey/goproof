package front

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const inventoryControls = "../../../docs/parity-lanes/inventory/controls"

// inventoryDoc reads a copy of an upstream file that this lane pinned under its
// own docs, with the two copyright lines, as the frontend lane does.
func inventoryDoc(t *testing.T, path ...string) []byte {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(append([]string{"..", "..", "..", "docs", "parity-lanes", "inventory", "upstream"}, path...)...))
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func control(t *testing.T, path ...string) []byte {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(append([]string{inventoryControls}, path...)...))
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// TestInFileHyperOptions: the hyper options are read as Gobra reads them
// (Config.scala:508-509, Hyper.withName), from any ##(..) of the file, also one
// in a line comment; any other option is refused, never ignored.
func TestInFileHyperOptions(t *testing.T) {
	for _, r := range []struct {
		src  string
		want HyperOptions
		ref  string // a part of the refusal, if any
	}{
		{src: "package p\n", want: HyperOptions{}},
		{src: "// ##(--hyperMode on)\npackage p\n", want: HyperOptions{Mode: "on"}},
		{src: "// ##(--hyperMode extended --enableExperimentalHyperFeatures)\npackage p\n", want: HyperOptions{Mode: "extended", Experimental: true}},
		{src: "// ##(--hyperMode off)\npackage p\n", want: HyperOptions{Mode: "off"}},
		{src: "// ##(--hyperMode noMajor)\npackage p\n", want: HyperOptions{Mode: "noMajor"}},
		{src: "// ##(-I ./x/)\n// ##(--hyperMode on)\npackage p\n", want: HyperOptions{Mode: "on"}},
		{src: "// ##(--hyperMode on --hyperMode on)\npackage p\n", want: HyperOptions{Mode: "on"}},
		{src: "// ##(--hyperMode on)\n// ##(--hyperMode off)\npackage p\n", ref: "hyper mode off after on"},
		{src: "// ##(--hyperMode sideways)\npackage p\n", ref: "unknown hyper mode sideways"},
		{src: "// ##(--hyperMode)\npackage p\n", ref: "--hyperMode without a mode"},
		{src: "// ##(--chop 2)\npackage p\n", ref: "unsupported option --chop"},
		{src: "// ##(-I)\npackage p\n", ref: "-I without a directory"},
	} {
		var dirs []string
		got, err := InFileOptions("p.gobra", []byte(r.src), func(d string) { dirs = append(dirs, d) })
		if r.ref != "" {
			if err == nil || !strings.Contains(err.Error(), r.ref) {
				t.Errorf("%q: got %v, want a refusal with %q", r.src, err, r.ref)
			}
			continue
		}
		if err != nil {
			t.Errorf("%q: refused: %v", r.src, err)
			continue
		}
		if got != r.want {
			t.Errorf("%q: got %+v, want %+v", r.src, got, r.want)
		}
		if r.src == "// ##(-I ./x/)\n// ##(--hyperMode on)\npackage p\n" && !slices.Equal(dirs, []string{"./x/"}) {
			t.Errorf("includes: got %q, want ./x/", dirs)
		}
	}
}

// TestHyperTypingMatchesUpstream: the typing of rel under each mode is the one
// of GhostExprTyping:133-135, on the lines that upstream's four rel-fail files
// annotate. The copies are pinned under docs/parity-lanes/inventory/upstream and
// checked by their SHA256 against the checkout gobra-d2c5af5. checkOnly types only,
// so this is the type error that Gobra reports; the refusal of the hyper mode is a
// step after typing on the loader's route (TestHyperRefusal, type-error-wins).
func TestHyperTypingMatchesUpstream(t *testing.T) {
	for _, r := range []struct {
		file   string
		sha256 string
		lines  []int
	}{
		// rel has the type of its expression: an int where a precondition must be a bool.
		{"rel-fail01.gobra", "1692a0261f8394555d1c41f3b4931beef13522bcc8b70bc4b7bc64c428ec013f", []int{9}},
		// extended with the flag: 0 and 1 are execution identifiers, 2 and 42 are not.
		{"rel-fail02.gobra", "92a997efc1ea824b1b0ca89e302e65e84c5e680f9d91282afb2e8b8e4fc2843f", []int{13, 15}},
		// the mode on does not type rel at all.
		{"rel-fail04.gobra", "bc303abfa45b010786d76bf26214d30280bbf569b9d57efe6a25d83a74202810", []int{10, 12}},
		// extended without the flag does not either.
		{"rel-fail05.gobra", "56fb2d312095d826610aca46ff45cf2e107b5bc7dcdf43811269c72cd6ce913e", []int{10, 12}},
	} {
		t.Run(r.file, func(t *testing.T) {
			src := inventoryDoc(t, "features", "hyper_properties", r.file)
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != r.sha256 {
				t.Fatal("the pinned file was changed")
			}
			c, err := checkOnly(r.file, src)
			if err != nil {
				t.Fatalf("refused: %v", err)
			}
			var lines []int
			if e := c.err(); e != nil {
				var typed *RawTypeErrors
				if !errors.As(e, &typed) {
					t.Fatalf("not type errors: %v", e)
				}
				for _, d := range typed.Diagnostics() {
					lines = append(lines, d.Position.Line)
				}
			}
			if !slices.Equal(lines, r.lines) {
				t.Fatalf("type errors on lines %v, upstream on %v", lines, r.lines)
			}
		})
	}
}

// TestHyperFormsTyping: low is Boolean and types its argument; lowContext is
// Boolean; rel is the type of its expression, and in extended mode with the
// flag a rel with 0 or 1 has no error (GhostExprTyping:131-135, :313-314).
func TestHyperFormsTyping(t *testing.T) {
	c, err := checkOnly("l.gobra", []byte("// ##(--hyperMode extended --enableExperimentalHyperFeatures)\npackage p\n\nensures low(res) && lowContext() && rel(res, 1) == rel(res, 0)\nfunc m(x int) (res int)\n"))
	if err != nil {
		t.Fatalf("refused: %v", err)
	}
	if e := c.err(); e != nil {
		t.Fatalf("type errors: %v", e)
	}
	c, err = checkOnly("l.gobra", []byte("package p\n\nensures low(res) == 1\nfunc m(x int) (res int)\n"))
	if err != nil {
		t.Fatalf("refused: %v", err)
	}
	// low is Boolean, so comparing it with 1 is a type error of Gobra's on line 4.
	if e := c.err(); e == nil {
		t.Fatal("low compared with 1 must be a type error, got none")
	} else {
		var typed *RawTypeErrors
		if !errors.As(e, &typed) {
			t.Fatalf("not type errors: %v", e)
		}
		if lines := diagnosticLines(typed); !slices.Equal(lines, []int{4}) {
			t.Fatalf("type errors on lines %v, want [4]", lines)
		}
	}
}

// TestHyperRefusal: without a type error, a file with a mode other than off, or
// with low, lowContext or rel, is undecided: refused, so neither a type error
// nor proved. It holds for an imported package's form and for the option of an
// imported file under the verified package's mode. A type error is still
// reported, as upstream reports it before any consistency check.
func TestHyperRefusal(t *testing.T) {
	includes := []string{filepath.Join(inventoryControls, "includes")}
	// refusedBy loads one control and wants the refusal of the hyper property
	// named in want, and no function lowered.
	refusedBy := func(t *testing.T, name, include string, want string) {
		t.Helper()
		sources := []PackageSource{{Name: name, Src: control(t, name)}}
		var options PackageOptions
		if include != "" {
			options.Include = []string{include}
		}
		p, err := LoadGobraPackage(sources, options)
		if err == nil {
			t.Fatalf("not refused: %d functions lowered", len(p.Functions))
		}
		if !strings.Contains(err.Error(), "hyper") && !strings.Contains(err.Error(), "low") && !strings.Contains(err.Error(), "rel ") {
			t.Fatalf("refused for another reason: %v", err)
		}
		if !strings.Contains(err.Error(), want) {
			t.Fatalf("got %v, want a refusal naming %q", err, want)
		}
	}
	t.Run("import-low.gobra", func(t *testing.T) { refusedBy(t, "import-low.gobra", includes[0], "low") })
	// In extended mode the mode itself is the reason named, whatever forms follow it.
	t.Run("import-plain-rel.gobra", func(t *testing.T) { refusedBy(t, "import-plain-rel.gobra", includes[0], "hyper mode extended") })
	t.Run("low-off.gobra", func(t *testing.T) { refusedBy(t, "low-off.gobra", "", "low") })
	t.Run("mode-on-no-low.gobra", func(t *testing.T) { refusedBy(t, "mode-on-no-low.gobra", "", "hyper mode on") })
	t.Run("rel-extended-verified.gobra", func(t *testing.T) { refusedBy(t, "rel-extended-verified.gobra", "", "hyper mode extended") })
	t.Run("type-error-wins.gobra", func(t *testing.T) {
		_, err := LoadGobraPackage([]PackageSource{{Name: "type-error-wins.gobra", Src: control(t, "type-error-wins.gobra")}}, PackageOptions{})
		var typed *RawTypeErrors
		if !errors.As(err, &typed) {
			t.Fatalf("got %v, want the type errors", err)
		}
		if lines := diagnosticLines(typed); !slices.Equal(lines, []int{9}) {
			t.Fatalf("type errors on lines %v, want [9]", lines)
		}
	})
}

// TestImportedFileModeIsNotRead: an imported file's own ##(..) hyper option is
// not read (Gobra.scala:274): the verified package asks for none and uses no
// hyper form, so whatever the loader says of it is not a hyper refusal.
func TestImportedFileModeIsNotRead(t *testing.T) {
	_, err := LoadGobraPackage([]PackageSource{{Name: "import-plain-with-mode.gobra", Src: control(t, "import-plain-with-mode.gobra")}}, PackageOptions{Include: []string{filepath.Join(inventoryControls, "includes")}})
	if err == nil {
		return // a legal file: loaded, and nothing of hyper was asked of it
	}
	if strings.Contains(err.Error(), "hyper") || strings.Contains(err.Error(), "low") || strings.Contains(err.Error(), "rel ") {
		t.Fatalf("refused for a hyper property, but the verified package has none: %v", err)
	}
}

func diagnosticLines(t *RawTypeErrors) []int {
	var lines []int
	for _, d := range t.Diagnostics() {
		lines = append(lines, d.Position.Line)
	}
	return lines
}

// TestHyperModesOfOnePackageAgree: two files of the verified package that ask
// for different modes are refused, as Gobra refuses them (Config.scala:673).
func TestHyperModesOfOnePackageAgree(t *testing.T) {
	a := []byte("// ##(--hyperMode on)\npackage p\n\nfunc a()\n")
	b := []byte("// ##(--hyperMode extended)\npackage p\n\nfunc b()\n")
	_, err := LoadGobraPackage([]PackageSource{{Name: "a.gobra", Src: a}, {Name: "b.gobra", Src: b}}, PackageOptions{})
	if err == nil || !strings.Contains(err.Error(), "hyper modes on and extended") {
		t.Fatalf("got %v, want a refusal naming both modes", err)
	}
	same := []byte("// ##(--hyperMode on --enableExperimentalHyperFeatures)\npackage p\n\nfunc b()\n")
	_, err = LoadGobraPackage([]PackageSource{{Name: "a.gobra", Src: a}, {Name: "b.gobra", Src: same}}, PackageOptions{})
	if !errors.Is(err, errRefused) {
		t.Fatalf("got %v, want the refusal of the mode on", err)
	}
}

// TestModeOffIsNotARefusal: a file that asks for the mode off, and uses no
// hyper form, is an ordinary file: it is not refused for its option comment.
func TestModeOffIsNotARefusal(t *testing.T) {
	lines, _, err := sharedLines("o.gobra", []byte("// ##(--hyperMode off)\npackage p\n\nensures res == x\nfunc m(x int) (res int) {\n\treturn x\n}\n"))
	if err != nil || len(lines) != 0 {
		t.Fatalf("got %v and errors on %v, want a file without a refusal", err, lines)
	}
	f, err := parseGobra(token.NewFileSet(), "o.gobra", []byte("// ##(--hyperMode off)\npackage p\n"))
	if err != nil || f.options || f.hyper != (HyperOptions{Mode: "off"}) {
		t.Fatalf("got %+v, %v, options=%v", f.hyper, err, f.options)
	}
}
