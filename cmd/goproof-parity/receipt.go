package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
)

// Decision bundles and their receipts, as
// docs/parity-packages/control/RECEIPTS.md defines them.

type receiptInput struct {
	Label  string `json:"label"`
	SHA256 string `json:"sha256"`
}

type receipt struct {
	Inputs        []receiptInput `json:"inputs"`
	InputCount    int            `json:"input_count"`
	OptionsSHA256 string         `json:"options_sha256"`
	DeciderSHA256 string         `json:"decider_sha256"`
	DecisionCount int            `json:"decision_count"`
	BundleSHA256  string         `json:"bundle_sha256"`
}

type decision[T any] struct {
	Label       string `json:"label"`
	InputSHA256 string `json:"input_sha256"`
	Value       T      `json:"value"`
}

func sha256Hex(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }

func receiptPath(bundle string) string { return bundle + ".receipt" }

// withdraw removes the receipt of a bundle that is about to be decided again.
func withdraw(bundle string) error {
	if err := os.Remove(receiptPath(bundle)); err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	return nil
}

// commit writes the bundle, then its receipt. Until the receipt is in place the
// bundle counts for nothing.
func commit[T any](bundle string, ds []decision[T], options, decider string) error {
	blob, err := json.MarshalIndent(ds, "", " ")
	if err != nil {
		return err
	}
	r := receipt{InputCount: len(ds), OptionsSHA256: options, DeciderSHA256: decider, DecisionCount: len(ds), BundleSHA256: sha256Hex(blob), Inputs: []receiptInput{}}
	for _, d := range ds {
		r.Inputs = append(r.Inputs, receiptInput{d.Label, d.InputSHA256})
	}
	note, err := json.MarshalIndent(r, "", " ")
	if err != nil {
		return err
	}
	if err := writeSynced(bundle, blob); err != nil {
		return err
	}
	return writeSynced(receiptPath(bundle), note)
}

func writeSynced(name string, data []byte) (err error) {
	f, err := os.CreateTemp(filepath.Dir(name), ".writing-*")
	if err != nil {
		return err
	}
	defer func() {
		if err != nil {
			err = errors.Join(err, os.Remove(f.Name()))
		}
	}()
	if _, err = f.Write(data); err != nil {
		return errors.Join(err, f.Close())
	}
	if err = f.Sync(); err != nil {
		return errors.Join(err, f.Close())
	}
	if err = f.Close(); err != nil {
		return err
	}
	return os.Rename(f.Name(), name)
}

// consume returns the decisions of a bundle if its receipt matches what is
// there now. Any error means that nothing in it was decided.
func consume[T any](bundle string, inputs []receiptInput, options, decider string) ([]decision[T], error) {
	note, err := os.ReadFile(receiptPath(bundle))
	if err != nil {
		return nil, fmt.Errorf("no receipt")
	}
	blob, err := os.ReadFile(bundle)
	if err != nil {
		return nil, fmt.Errorf("no bundle")
	}
	var r receipt
	if json.Unmarshal(note, &r) != nil {
		return nil, fmt.Errorf("unreadable receipt")
	}
	switch {
	case r.InputCount != len(inputs) || !slices.Equal(r.Inputs, inputs):
		return nil, fmt.Errorf("stale receipt: other inputs")
	case r.OptionsSHA256 != options:
		return nil, fmt.Errorf("stale receipt: other options")
	case r.DeciderSHA256 != decider:
		return nil, fmt.Errorf("stale receipt: another verifier")
	case r.BundleSHA256 != sha256Hex(blob):
		return nil, fmt.Errorf("the bundle is not the one of its receipt")
	}
	var ds []decision[T]
	d := json.NewDecoder(bytes.NewReader(blob))
	if d.Decode(&ds) != nil {
		return nil, fmt.Errorf("unreadable bundle")
	}
	if len(ds) != r.DecisionCount || len(ds) != len(inputs) {
		return nil, fmt.Errorf("another number of decisions than inputs")
	}
	for i, x := range ds {
		if (receiptInput{x.Label, x.InputSHA256}) != inputs[i] {
			return nil, fmt.Errorf("a decision about another input")
		}
	}
	return ds, nil
}
