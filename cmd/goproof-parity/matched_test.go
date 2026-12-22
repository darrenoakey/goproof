package main

import (
	"context"
	"os"
	"testing"
	"time"
)

// These rows matched before anything protected them.
func TestOtherMatchedFilesStayMatched(t *testing.T) {
	c, err := loadMatchedCorpus(os.DirFS("../../docs/parity-matched"))
	if err != nil {
		t.Fatal(err)
	}
	r := replay(context.Background(), c, time.Minute)
	for _, row := range r.Cases {
		if row.Status != matched {
			t.Errorf("%s: %s: %s", row.ID, row.Status, row.Detail)
		}
	}
	if !r.Complete || len(r.Cases) != 12 {
		t.Errorf("inventory changed: %+v", r.Counts)
	}
}
