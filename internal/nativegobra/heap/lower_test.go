package heap

import (
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"strings"
	"testing"
)

func load(t *testing.T, src []byte) (*token.FileSet, *types.Package, *ast.File) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "flags.go", src, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := new(types.Config).Check(file.Name.Name, fset, []*ast.File{file}, nil)
	if err != nil {
		t.Fatal(err)
	}
	return fset, pkg, file
}

func TestRefusesUnsupported(t *testing.T) {
	cases := map[string]string{
		"old without requires frame":     "// @ ensures old(*p)\nfunc F(p *bool) {}",
		"old not framed by result guard": "// @ ensures value || old(*p)\nfunc F(p *bool) (value bool) { return true }",
		"block annotation":               "/* @ requires false */\n// @ ensures true\nfunc F(p *bool) {}",

		"wrong pointee":           "// @ ensures true\nfunc F(p *string) {}",
		"unsafe store shape":      "// @ ensures true\nfunc F(p *bool) { p = nil }",
		"loop control flow":       "// @ ensures true\nfunc F(p *bool) { for *p {} }",
		"local alias":             "// @ ensures true\nfunc F(p *bool) { q := p; *q = true }",
		"body annotation":         "// @ ensures true\nfunc F(p *bool) {\n// @ inhale acc(p)\n}",
		"unframed pre":            "// @ requires *p && acc(p)\n// @ ensures true\nfunc F(p *bool) {}",
		"unframed post":           "// @ requires acc(p)\n// @ ensures *p\nfunc F(p *bool) {}",
		"old noncell":             "// @ ensures old(p) == p\nfunc F(p *bool) {}",
		"unsupported dereference": "// @ ensures true\nfunc F(p *bool) { *(&*p) = true }",
		"nonformal resource":      "// @ requires acc(&*p)\n// @ ensures true\nfunc F(p *bool) {}",
		"symbolic permission":     "// @ requires acc(p, n/2)\n// @ ensures true\nfunc F(p *bool) {}",
		"large fraction":          "// @ requires acc(p, 2/1)\n// @ ensures true\nfunc F(p *bool) {}",
		"zero fraction":           "// @ requires acc(p, 0/1)\n// @ ensures true\nfunc F(p *bool) {}",
		"divide by zero":          "// @ requires acc(p, 1/0)\n// @ ensures true\nfunc F(p *bool) {}",
		"nested resource":         "// @ requires p == nil || acc(p)\n// @ ensures true\nfunc F(p *bool) {}",
		"shadow true":             "const true = 0 == 1\n// @ ensures true\nfunc F(p *bool) {}",
		"shadow old":              "func old(x bool) bool {return x}\n// @ ensures old(*p)\nfunc F(p *bool) {}",
		"shadow acc":              "func acc(p *bool) bool {return true}\n// @ requires acc(p)\n// @ ensures true\nfunc F(p *bool) {}",
		"trusted":                 "// @ trusted\n// @ ensures true\nfunc F(p *bool) {}",
		"too many pointers":       "// @ ensures true\nfunc F(p,q,r,s *bool) {}",
	}
	for name, text := range cases {
		t.Run(name, func(t *testing.T) {
			fset, pkg, file := load(t, []byte("package flags\n"+text))
			fn := file.Decls[len(file.Decls)-1].(*ast.FuncDecl)
			if !Applicable(fn) {
				t.Fatal("not routed to heap")
			}
			if _, err := Lower(fset, pkg, file, fn); !errors.Is(err, ErrUnsupported) {
				t.Fatalf("got %v", err)
			}
		})
	}
}

func lowerFlags(t *testing.T) map[string]Function {
	t.Helper()
	src, err := os.ReadFile("testdata/flags.go")
	if err != nil {
		t.Fatal(err)
	}
	fset, pkg, file := load(t, src)
	out := make(map[string]Function)
	for _, decl := range file.Decls {
		f, err := Lower(fset, pkg, file, decl.(*ast.FuncDecl))
		if err != nil {
			t.Fatal(err)
		}
		out[f.Name] = f
	}
	return out
}

func TestLayoutWitnessMetadata(t *testing.T) {
	f := lowerFlags(t)["SetWithJoinedPermission"]
	if len(f.Layouts) != 5 || len(f.Inputs) != 3 || strings.Join(f.Pointers, ",") != "dst,alias" {
		t.Fatalf("unexpected witness metadata: %+v", f)
	}
	if f.Inputs[0].Name != "$heap-layout" || f.Inputs[1].Name != "$heap-entry-1" {
		t.Fatal("missing synthetic input labels")
	}
}
