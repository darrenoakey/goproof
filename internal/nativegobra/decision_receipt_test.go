package nativegobra_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// The consumer side of docs/parity-packages/control/RECEIPTS.md.

type decisionInput struct {
	Label  string `json:"label"`
	SHA256 string `json:"sha256"`
}

type decisionReceipt struct {
	Inputs        []decisionInput `json:"inputs"`
	InputCount    int             `json:"input_count"`
	OptionsSHA256 string          `json:"options_sha256"`
	DeciderSHA256 string          `json:"decider_sha256"`
	DecisionCount int             `json:"decision_count"`
	BundleSHA256  string          `json:"bundle_sha256"`
}

type oracleDecision struct {
	Label       string `json:"label"`
	InputSHA256 string `json:"input_sha256"`
	Status      string `json:"status"`
	Witness     *int   `json:"witness"`
}

func sha256Hex(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

// canonicalDigest is the digest of a JSON value with sorted keys and no spaces,
// as the oracle computes it. Values the two languages would write differently
// get different digests, and so are refused.
func canonicalDigest(raw []byte) (string, error) {
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var v any
	if err := d.Decode(&v); err != nil {
		return "", err
	}
	var b bytes.Buffer
	e := json.NewEncoder(&b)
	e.SetEscapeHTML(false)
	if err := e.Encode(v); err != nil {
		return "", err
	}
	return sha256Hex(bytes.TrimSuffix(b.Bytes(), []byte("\n"))), nil
}

// decodeExactly decodes one JSON value with no unknown field and nothing after it.
func decodeExactly(b []byte, into any) error {
	d := json.NewDecoder(bytes.NewReader(b))
	d.DisallowUnknownFields()
	if err := d.Decode(into); err != nil {
		return err
	}
	if _, err := d.Token(); err != io.EOF {
		return errors.New("data after the value")
	}
	return nil
}

// consumeDecisions returns the decisions of a bundle, one for each input and in
// their order, or why there are none. The caller computes inputs, options and
// decider from what is there now. There is no partial result and no fallback.
func consumeDecisions(bundle string, inputs []decisionInput, options, decider []byte) ([]oracleDecision, error) {
	rb, err := os.ReadFile(bundle + ".receipt")
	if err != nil {
		return nil, fmt.Errorf("no receipt: %w", err)
	}
	blob, err := os.ReadFile(bundle)
	if err != nil {
		return nil, fmt.Errorf("no bundle: %w", err)
	}
	var r decisionReceipt
	if err := decodeExactly(rb, &r); err != nil {
		return nil, fmt.Errorf("unreadable receipt: %w", err)
	}
	switch {
	case r.InputCount != len(inputs) || len(r.Inputs) != len(inputs):
		return nil, errors.New("stale receipt: input count differs")
	case !slices.Equal(r.Inputs, inputs):
		return nil, errors.New("stale receipt: inputs differ")
	case r.OptionsSHA256 != sha256Hex(options):
		return nil, errors.New("stale receipt: options differ")
	case r.DeciderSHA256 != sha256Hex(decider):
		return nil, errors.New("stale receipt: decider differs")
	case r.BundleSHA256 != sha256Hex(blob):
		return nil, errors.New("the receipt is for another bundle")
	}
	var doc struct {
		Decisions []oracleDecision `json:"decisions"`
	}
	if err := decodeExactly(blob, &doc); err != nil {
		return nil, fmt.Errorf("unreadable bundle: %w", err)
	}
	if len(doc.Decisions) != r.DecisionCount || len(doc.Decisions) != len(inputs) {
		return nil, errors.New("decision count differs")
	}
	for i, d := range doc.Decisions {
		if d.Label != inputs[i].Label || d.InputSHA256 != inputs[i].SHA256 {
			return nil, fmt.Errorf("decision %d is about another input", i)
		}
		if !(d.Status == "proved" && d.Witness == nil || d.Status == "refuted" && d.Witness != nil) {
			return nil, fmt.Errorf("decision %d is malformed", i)
		}
	}
	return doc.Decisions, nil
}

// The digest is the one control_oracle.py's canonical and sha give for the same value.
func TestCanonicalDigestMatchesOracle(t *testing.T) {
	raw := `{ "b": [1, -3, null, true], "a": "x < 1 && y > 2\t\"q\"\n" }`
	got, err := canonicalDigest([]byte(raw))
	if want := "4c0911697cf51f15ff47c1b2bc49e82f63e98ef18658282df365e2e546369c52"; err != nil || got != want {
		t.Fatalf("got %s, %v; want %s", got, err, want)
	}
}

func TestDecisionReceiptFailsClosed(t *testing.T) {
	witness := 7
	options, decider := []byte("{}"), []byte("decider 1")
	inputs := []decisionInput{{"0", sha256Hex([]byte("a"))}, {"1", sha256Hex([]byte("b"))}}
	good := []oracleDecision{{"0", inputs[0].SHA256, "proved", nil}, {"1", inputs[1].SHA256, "refuted", &witness}}
	encode := func(v any) []byte {
		b, err := json.Marshal(v)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	bundleOf := func(ds []oracleDecision) []byte { return encode(map[string]any{"decisions": ds}) }
	receiptFor := func(blob []byte, n int) decisionReceipt {
		return decisionReceipt{inputs, len(inputs), sha256Hex(options), sha256Hex(decider), n, sha256Hex(blob)}
	}
	blob := bundleOf(good)
	receipt := encode(receiptFor(blob, 2))
	vouched := func(ds []oracleDecision) (b, r []byte) { // a receipt that matches bad contents
		b = bundleOf(ds)
		return b, encode(receiptFor(b, len(ds)))
	}
	short, shortReceipt := vouched(good[:1])
	other, otherReceipt := vouched([]oracleDecision{good[0], {"1", sha256Hex([]byte("old")), "refuted", &witness}})
	unknown, unknownReceipt := vouched([]oracleDecision{good[0], {"1", inputs[1].SHA256, "undecided", nil}})
	bare, bareReceipt := vouched([]oracleDecision{good[0], {"1", inputs[1].SHA256, "refuted", nil}})
	legacy := []byte(`{"0": {"f": {"status": "proved", "witness": null}}}`)

	for _, c := range []struct {
		name            string
		bundle, receipt []byte // nil: no such file
		inputs          []decisionInput
		options         string
		decider         string
		want            string // "" when the decisions are to be used
	}{
		{"matching", blob, receipt, inputs, "{}", "decider 1", ""},
		{"no receipt", blob, nil, inputs, "{}", "decider 1", "no receipt"},
		{"no bundle", nil, receipt, inputs, "{}", "decider 1", "no bundle"},
		{"empty receipt", blob, []byte{}, inputs, "{}", "decider 1", "unreadable receipt"},
		{"two receipts", blob, slices.Concat(receipt, receipt), inputs, "{}", "decider 1", "unreadable receipt"},
		{"null receipt", blob, []byte("null"), inputs, "{}", "decider 1", "input count differs"},
		{"input added", blob, receipt, append(slices.Clone(inputs), inputs[0]), "{}", "decider 1", "input count differs"},
		{"input changed", blob, receipt, []decisionInput{inputs[0], {"1", sha256Hex([]byte("c"))}}, "{}", "decider 1", "inputs differ"},
		{"inputs reordered", blob, receipt, []decisionInput{inputs[1], inputs[0]}, "{}", "decider 1", "inputs differ"},
		{"options changed", blob, receipt, inputs, `{"n":1}`, "decider 1", "options differ"},
		{"decider changed", blob, receipt, inputs, "{}", "decider 2", "decider differs"},
		{"bundle truncated", blob[:20], receipt, inputs, "{}", "decider 1", "another bundle"},
		{"bundle of the old format", legacy, encode(receiptFor(legacy, 2)), inputs, "{}", "decider 1", "unreadable bundle"},
		{"decision missing", short, shortReceipt, inputs, "{}", "decider 1", "decision count differs"},
		{"old decision kept", other, otherReceipt, inputs, "{}", "decider 1", "about another input"},
		{"unknown status", unknown, unknownReceipt, inputs, "{}", "decider 1", "malformed"},
		{"refuted without a witness", bare, bareReceipt, inputs, "{}", "decider 1", "malformed"},
	} {
		t.Run(c.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "decisions.json")
			for name, b := range map[string][]byte{path: c.bundle, path + ".receipt": c.receipt} {
				if b == nil {
					continue
				}
				if err := os.WriteFile(name, b, 0o644); err != nil {
					t.Fatal(err)
				}
			}
			got, err := consumeDecisions(path, c.inputs, []byte(c.options), []byte(c.decider))
			if c.want == "" {
				if err != nil || len(got) != 2 || got[0].Status != "proved" || got[1].Status != "refuted" {
					t.Fatalf("got %v, %v; want both decisions", got, err)
				}
				return
			}
			if err == nil || got != nil || !strings.Contains(err.Error(), c.want) {
				t.Fatalf("got %v, %v; want no decisions: %s", got, err, c.want)
			}
		})
	}
}
