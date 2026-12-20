// Code that touches defined integer types without any overflow-capable
// operation, plus one bounded operation. All must prove; only GuardedSafe is
// rewritten.
package ctl

import "time"

type D int64

// goproof:obligation C-COMPARE
// @ ensures r == (d < e)
func Compare(d, e time.Duration) (r bool) { return d < e }

// goproof:obligation C-CONST
// @ ensures r == 150 * time.Second
func Const() (r time.Duration) { return 2*time.Minute + 30*time.Second }

// goproof:obligation C-SAME-WIDTH
// @ ensures r == time.Duration(s)
func SameWidth(s int64) (r time.Duration) { return time.Duration(s) }

// goproof:obligation C-WIDEN
// @ ensures r == int64(s)
func Widen(s int32) (r int64) { return int64(s) }

// goproof:obligation C-GHOST-ONLY
// @ ensures r <= 1000 * time.Hour && r == time.Hour
func GhostOnly() (r time.Duration) { return time.Hour }

// goproof:obligation C-INT-ONLY
// @ requires 0 <= n && n < 1000
// @ ensures r == 2 * n
func IntOnly(n int) (r int) { return n * 2 }

// goproof:obligation C-GUARDED-SAFE
// @ requires 0 <= d && d <= time.Hour
// @ ensures r == 2 * d
func GuardedSafe(d time.Duration) (r time.Duration) { return d * 2 }

// goproof:obligation C-CALLS-GUARDED
// @ ensures r == 2 * time.Hour
func CallsGuarded() (r time.Duration) { return GuardedSafe(time.Hour) }

// unregistered helper: removed by staging, its arithmetic is irrelevant.
func helper(d D) D { return d * 1000 }
