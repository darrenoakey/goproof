package front_test

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/darrenoakey/goproof/internal/nativegobra"
	"github.com/darrenoakey/goproof/internal/nativegobra/front"
)

// The ground files of lane collections through the real path: each pinned
// file is loaded with LoadGobraPackage, every function is proved with
// nativegobra.NewProver, and (line, error id) is compared with upstream's
// annotations by the rules of review/COMPARISON.md:
//
//   - ExpectedOutput(K) accepts an error whose id is K or starts with "K:".
//   - ExpectedOutput(K:V) accepts an error whose first two parts are K and V.
//   - One annotation covers any number of errors on its line.
//   - An error with no annotation on its line, or an annotation that no error
//     matched, is a disagreement.
//
// Three lists are printed separately: agree, disagree, undecided with its
// reason. A function that is proved although an error is annotated in it
// fails the test by itself (a false proof).
//
// Not compiled and not run (hold in force). The bytes are pinned by
// TestCollectionsFixturesAreFrozen.

// collAnnotatedInside reports whether an annotated line lies in a function's
// body: after its declaration line and before the next function.
func collAnnotatedInside(annotated map[int]bool, from, to int) bool {
	for line := range annotated {
		if from < line && line < to {
			return true
		}
	}
	return false
}

// collVerdict is one file's outcome.
type collVerdict struct {
	class  string // agree, disagree, undecided
	reason string
}

// collID is the Gobra id of an outcome's reason: what follows "gobra: ", or
// the whole reason when it names no Gobra id.
func collID(reason string) string {
	if id, ok := front.GobraID(reason); ok {
		return id
	}
	return reason
}

// collAccepts is OutputAnnotationId.matches of upstream.
func collAccepts(annotation, id string) bool {
	a, i := strings.SplitN(annotation, ":", 2), strings.SplitN(id, ":", 2)
	if len(a) == 1 {
		return i[0] == a[0]
	}
	return len(i) == 2 && i[0] == a[0] && i[1] == a[1]
}

// collCompare applies the rules to the errors of one file. anyUndecided
// says whether a function's proof ended without a verdict.
//
//   - an error no annotation on its line accepts: disagree;
//   - an annotated error missing: undecided while a function is undecided
//     (COMPARISON.md, class 4), otherwise disagree;
//   - else agree.
func collCompare(annotations []collAnnotation, errs []collSite, anyUndecided bool) collVerdict {
	byLine := map[int][]string{}
	for _, a := range annotations {
		byLine[a.Line] = append(byLine[a.Line], a.ID)
	}
	for _, e := range errs {
		accepted := false
		for _, a := range byLine[e.line] {
			if collAccepts(a, e.id) {
				accepted = true
				break
			}
		}
		if !accepted {
			return collVerdict{"disagree", fmt.Sprintf("line %d: error %q has no annotation that accepts it", e.line, e.id)}
		}
	}
	var missing []string
	for _, a := range annotations {
		found := false
		for _, e := range errs {
			if e.line == a.Line && collAccepts(a.ID, e.id) {
				found = true
			}
		}
		if !found {
			missing = append(missing, fmt.Sprintf("line %d: no error for %s", a.Line, a.ID))
		}
	}
	if len(missing) != 0 {
		why := "annotated error missing: " + strings.Join(missing, "; ")
		if anyUndecided {
			return collVerdict{"undecided", why}
		}
		return collVerdict{"disagree", why}
	}
	if anyUndecided {
		// Every error that came agrees with an annotation, but a function
		// ended without a verdict: the file is not decided.
		return collVerdict{"undecided", "a function ended without a verdict"}
	}
	return collVerdict{"agree", ""}
}

type collAnnotation struct {
	ID   string `json:"id"`
	Line int    `json:"line"`
}

// collGroundCase is a ground file's row in fixtures.json.
type collGroundCase struct {
	ID             string `json:"id"`
	Path           string `json:"path"`
	SHA256         string `json:"sha256"`
	NeedsSizeFacts bool   `json:"needs_size_facts"`
	Prove          bool   `json:"prove"` // proved here though it is no ground file
	Reference      struct {
		UpstreamPath string           `json:"upstream_path"`
		Annotations  []collAnnotation `json:"annotations"`
	} `json:"reference"`
}

func collGroundCases(t *testing.T) []collGroundCase {
	t.Helper()
	raw, err := os.ReadFile(collManifest)
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Cases []collGroundCase `json:"cases"`
	}
	if err := json.Unmarshal(raw, &m); err != nil {
		t.Fatal(err)
	}
	var out []collGroundCase
	ground := 0
	for _, c := range m.Cases {
		if strings.HasPrefix(c.ID, "coll-ground-") {
			ground++
		} else if !c.Prove {
			continue
		}
		out = append(out, c)
	}
	if ground != 116 {
		t.Fatalf("want 116 ground cases, got %d", ground)
	}
	return out
}

func TestCollectionsGroundFilesThroughTheProver(t *testing.T) {
	var agree, disagree, undecided, sizes []string
	falseProof := []string{}
	for _, c := range collGroundCases(t) {
		c := c
		t.Run(c.ID, func(t *testing.T) {
			src, err := os.ReadFile(filepath.Join(collFixtures, c.Path))
			if err != nil {
				t.Fatal(err)
			}
			if sum := sha256.Sum256(src); hex.EncodeToString(sum[:]) != c.SHA256 {
				t.Fatalf("%s: fixture changed", c.Path)
			}
			p, loadErr := front.LoadGobraPackage([]front.PackageSource{{Name: c.Reference.UpstreamPath, Src: src}}, front.PackageOptions{})
			if loadErr != nil {
				var typed *front.RawTypeErrors
				if errors.As(loadErr, &typed) {
					undecided = append(undecided, c.ID+": type error on a ground file: "+loadErr.Error())
				} else {
					undecided = append(undecided, c.ID+": refused: "+loadErr.Error())
				}
				if c.NeedsSizeFacts {
					sizes = append(sizes, c.ID)
				}
				return
			}
			prover := nativegobra.NewProver(p.Functions)
			var errs []collSite
			annotatedIn := map[int]bool{}
			for _, a := range c.Reference.Annotations {
				annotatedIn[a.Line] = true
			}
			unknown := []string{}
			// The fallback extent of a function: the next one's first line, as
			// functions are lowered in source order.
			start := make([]int, len(p.Functions))
			for i, fn := range p.Functions {
				start[i] = fn.Position.Line
			}
			for i, fn := range p.Functions {
				end := 1 << 30
				if i+1 < len(start) {
					end = start[i+1]
				}
				ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
				out := prover.Prove(ctx, fn.Name)
				cancel()
				if out.Position.Filename == "" {
					out.Position = fn.Position
				}
				switch out.Status {
				case "proved":
					// A function with an annotated error must not be proved.
					// Function.End is the position just after the body, set only
					// where the jump executor lowered the function; when it is
					// not valid, the bound is the start of the next function in
					// source order.
					to := end
					if fn.End.IsValid() && fn.End.Line >= fn.Position.Line {
						to = fn.End.Line + 1
					}
					if collAnnotatedInside(annotatedIn, fn.Position.Line, to) {
						falseProof = append(falseProof, fmt.Sprintf("%s: %s proved although an error is annotated in it", c.ID, fn.Name))
					}
				case "counterexample":
					errs = append(errs, collSite{out.Position.Line, collID(out.Reason)})
				default:
					unknown = append(unknown, fn.Name+": "+out.Reason)
				}
			}
			v := collCompare(c.Reference.Annotations, errs, len(unknown) != 0)
			if v.class == "undecided" && len(unknown) != 0 {
				if v.reason != "" {
					v.reason += "; "
				}
				v.reason += "function undecided: " + strings.Join(unknown, "; ")
			}
			switch v.class {
			case "agree":
				agree = append(agree, c.ID)
			case "disagree":
				disagree = append(disagree, c.ID+": "+v.reason)
			default:
				undecided = append(undecided, c.ID+": "+v.reason)
			}
			if c.NeedsSizeFacts {
				sizes = append(sizes, c.ID)
			}
		})
	}
	sort.Strings(agree)
	sort.Strings(disagree)
	sort.Strings(undecided)
	sort.Strings(sizes)
	report := func(title string, xs []string) string {
		s := fmt.Sprintf("\n%s (%d):\n", title, len(xs))
		for _, x := range xs {
			s += "  " + x + "\n"
		}
		return s
	}
	t.Logf("collections ground files%s%s%s%s",
		report("agree", agree), report("disagree", disagree), report("undecided", undecided),
		report("need size facts, with the solver lane (per the token inventory)", sizes))
	if len(falseProof) != 0 {
		t.Fatalf("false proofs:\n  %s", strings.Join(falseProof, "\n  "))
	}
	if len(disagree) != 0 {
		t.Errorf("disagreements:\n  %s", strings.Join(disagree, "\n  "))
	}
	// Undecided is reported, not failed: it is the expected state before the
	// other lanes land, and never a pass.
}
