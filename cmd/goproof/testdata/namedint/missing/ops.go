// Each function performs one unguarded operation that can overflow for some
// input. Before the named-int guard, Gobra flagged only I64Mul.
package ops

import "time"

type D int64

type U8 uint8

type AD = time.Duration

// goproof:obligation M-DUR-MUL
// @ ensures true
func DurMul(s time.Duration) time.Duration { return s * 3 }

// goproof:obligation M-D-MUL
// @ ensures true
func DMul(s D) D { return s * 3 }

// goproof:obligation M-U8-ADD
// @ ensures true
func U8Add(s U8) U8 { return s + 1 }

// goproof:obligation M-ALIAS-MUL
// @ ensures true
func AliasMul(s AD) AD { return s * 3 }

// goproof:obligation M-OPASSIGN
// @ ensures true
func OpAssign(s time.Duration) time.Duration {
	s *= 3
	return s
}

// goproof:obligation M-INC
// @ ensures true
func Inc(s D) D {
	s++
	return s
}

// goproof:obligation M-NEG
// @ ensures true
func Neg(s D) D { return -s }

// goproof:obligation M-SHL
// @ ensures true
func Shl(s D) D { return s << 3 }

// goproof:obligation M-NARROW-NAMED
// @ ensures true
func NarrowNamed(s int64) U8 { return U8(s) }

// goproof:obligation M-NAMED-TO-NAMED
// @ ensures true
func NamedToNamed(s D) U8 { return U8(s) }

// goproof:obligation M-NAMED-TO-BASIC
// @ ensures true
func NamedToBasic(s D) int32 { return int32(s) }

// goproof:obligation M-I64-CONTROL
// @ ensures true
func I64Mul(s int64) int64 { return s * 3 }
