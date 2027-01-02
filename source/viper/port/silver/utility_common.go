// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/Common.scala

package silver

import (
	"bufio"
	"fmt"
	"math/big"
	"os"
	"reflect"

	"gobra-direct/viper/rt"
)

// StructuralEquality is the trait giving structural equals and hashCode, driven by EqualityDefiningMembers.
// Implementors must provide EqualityDefiningMembers, and their Equals and HashCode methods delegate to
// StructuralEquality_Equals and StructuralEquality_HashCode.
type StructuralEquality interface {
	EqualityDefiningMembers() []any
}

// StructuralEquality_Equals is the equals override of trait StructuralEquality.
func StructuralEquality_Equals(self, other any) bool {
	if rt.Same(self, other) {
		return true
	}
	se, ok := other.(StructuralEquality)
	if !ok || reflect.TypeOf(self) != reflect.TypeOf(other) {
		return false
	}
	return rt.Equal(self.(StructuralEquality).EqualityDefiningMembers(), se.EqualityDefiningMembers())
}

// StructuralEquality_HashCode is the hashCode override of trait StructuralEquality.
// The Scala val passes the whole equalityDefiningMembers Seq as a single element to generateHashCode.
func StructuralEquality_HashCode(self any) int32 {
	return Common.GenerateHashCode(self.(StructuralEquality).EqualityDefiningMembers())
}

// CommonT is the object Common: utilities that are not tied to Silver itself.
//
// TODO: Move into a 'common' sub-project inside Silver (similar to Silicon's
//
//	'common' sub-project). If done, consider introducing sub-packages,
//	for example, 'io'.
type CommonT struct{ _ byte }

var Common = &CommonT{}

// GenerateHashCode takes from scala -print when working with case classes.
func (*CommonT) GenerateHashCode(xs ...any) int32 {
	var code int32 = 0

	for _, x := range xs {
		var h int32 = 0
		if x != nil {
			h = rt.Hash(x)
		}
		code = code*41 + h
	}

	return code
}

// ToFile writes the `contents` to the given `file`. Existing content will be overwritten.
//
// contents: The content to write.
// file: The file to which the content will be written.
func (c *CommonT) ToFile(contents string, file *rt.Path) {
	sink := c.PrintWriter(file, true, false)

	sink.Write(contents)
	sink.Close()
}

// PrintWriter creates a java.io.PrintWriter with `autoFlush` enabled that writes to the given `file`.
// File.mkdirs() is called to ensure that the file path exists.
//
// file: Is assumed to denote a file, not a directory.
// autoFlush: Passed on to Java's PrintWriter.
// appendMode: Passed on to Java's FileWriter (the Scala parameter `append`).
// returns: The instantiated sink.
func (*CommonT) PrintWriter(file *rt.Path, autoFlush bool, appendMode bool) *JPrintWriter {
	pf := file.GetParent()
	if pf != nil {
		pf.MkDirs()
	}

	return NewJPrintWriter(file, autoFlush, appendMode)
}

// JPrintWriter stands in for java.io.PrintWriter over java.io.BufferedWriter over java.io.FileWriter.
type JPrintWriter struct {
	f         *os.File
	w         *bufio.Writer
	autoFlush bool
}

// NewJPrintWriter opens the file like java.io.FileWriter(file, append) does.
func NewJPrintWriter(file *rt.Path, autoFlush bool, appendMode bool) *JPrintWriter {
	flags := os.O_WRONLY | os.O_CREATE | os.O_TRUNC
	if appendMode {
		flags = os.O_WRONLY | os.O_CREATE | os.O_APPEND
	}
	f, err := os.OpenFile(file.String(), flags, 0o666)
	if err != nil {
		panic(rt.NewFileNotFoundException(file.String(), err))
	}
	return &JPrintWriter{f: f, w: bufio.NewWriter(f), autoFlush: autoFlush}
}

// Write is java.io.PrintWriter.write(String).
func (p *JPrintWriter) Write(s string) { p.w.WriteString(s) }

// Println is java.io.PrintWriter.println(String); it flushes when autoFlush is enabled.
func (p *JPrintWriter) Println(s string) {
	p.w.WriteString(s + "\n")
	if p.autoFlush {
		p.w.Flush()
	}
}

// Flush is java.io.PrintWriter.flush().
func (p *JPrintWriter) Flush() { p.w.Flush() }

// Close is java.io.PrintWriter.close().
func (p *JPrintWriter) Close() {
	p.w.Flush()
	p.f.Close()
}

// OptionOps is the implicit value class adding mapOrElse to Option.
type OptionOps[A any] struct {
	op rt.Option[A]
}

func NewOptionOps[A any](op rt.Option[A]) *OptionOps[A] { return &OptionOps[A]{op} }

// OptionOps_MapOrElse is the mapOrElse method of OptionOps.
func OptionOps_MapOrElse[A, B any](self *OptionOps[A], f func(A) B, default_ func() B) B {
	if a, ok := self.op.Unpack(); ok {
		return f(a)
	}
	return default_()
}

// Common_Rational is a rational number over BigInt, normalised by the gcd of numerator and denominator.
type Common_Rational struct {
 sourceRational *sourceRationalOwner
	n, d        *big.Int
	g           *big.Int
	numerator   *big.Int
	denominator *big.Int
	str         rt.Lazy[string]
}

func NewCommon_Rational(n, d *big.Int) *Common_Rational {
	rt.Require(d.Sign() != 0, func() string { return "Denominator of Rational must not be 0." })
	r := &Common_Rational{n: n, d: d}
	r.g = new(big.Int).GCD(nil, nil, n, d)
	r.numerator = new(big.Int).Mul(new(big.Int).Quo(n, r.g), big.NewInt(int64(d.Sign())))
	r.denominator = new(big.Int).Quo(new(big.Int).Abs(d), r.g)
	return r
}

func (r *Common_Rational) Numerator() *big.Int   {r.requireOrdinarySourceRational(); return r.numerator }
func (r *Common_Rational) Denominator() *big.Int {r.requireOrdinarySourceRational(); return r.denominator }

func (r *Common_Rational) Plus(that *Common_Rational) *Common_Rational {
    r.requireOrdinarySourceRational()
    if that!=nil{that.requireOrdinarySourceRational()}
	newNum := new(big.Int).Add(
		new(big.Int).Mul(r.numerator, that.denominator),
		new(big.Int).Mul(that.numerator, r.denominator))
	newDen := new(big.Int).Mul(r.denominator, that.denominator)
	return NewCommon_Rational(newNum, newDen)
}

func (r *Common_Rational) Minus(that *Common_Rational) *Common_Rational {
    r.requireOrdinarySourceRational()
    if that!=nil{that.requireOrdinarySourceRational()}
	return r.Plus(that.Unary_Minus())
}

func (r *Common_Rational) Unary_Minus() *Common_Rational {
    r.requireOrdinarySourceRational()
	return NewCommon_Rational(new(big.Int).Neg(r.numerator), r.denominator)
}

func (r *Common_Rational) Abs() *Common_Rational {
    r.requireOrdinarySourceRational()
	return NewCommon_Rational(new(big.Int).Abs(r.numerator), r.denominator)
}

func (r *Common_Rational) Signum() *Common_Rational {
    r.requireOrdinarySourceRational()
	return NewCommon_Rational(big.NewInt(int64(r.numerator.Sign())), big.NewInt(1))
}

func (r *Common_Rational) Times(that *Common_Rational) *Common_Rational {
    r.requireOrdinarySourceRational()
    if that!=nil{that.requireOrdinarySourceRational()}
	return NewCommon_Rational(
		new(big.Int).Mul(r.numerator, that.numerator),
		new(big.Int).Mul(r.denominator, that.denominator))
}

func (r *Common_Rational) Div(that *Common_Rational) *Common_Rational {
    r.requireOrdinarySourceRational()
    if that!=nil{that.requireOrdinarySourceRational()}
	return r.Times(that.Inverse())
}

func (r *Common_Rational) Inverse() *Common_Rational {
    r.requireOrdinarySourceRational()
	return NewCommon_Rational(r.denominator, r.numerator)
}

// Compare is the compare method (Ordered[Rational]).
func (r *Common_Rational) Compare(that *Common_Rational) int {
    r.requireOrdinarySourceRational()
    if that!=nil{that.requireOrdinarySourceRational()}
	return new(big.Int).Sub(
		new(big.Int).Mul(r.numerator, that.denominator),
		new(big.Int).Mul(that.numerator, r.denominator)).Sign()
}

// Ordered[Rational] members, derived from compare.
func (r *Common_Rational) CompareTo(that *Common_Rational) int { return r.Compare(that) }
func (r *Common_Rational) Lt(that *Common_Rational) bool       { return r.Compare(that) < 0 }
func (r *Common_Rational) Gt(that *Common_Rational) bool       { return r.Compare(that) > 0 }
func (r *Common_Rational) Le(that *Common_Rational) bool       { return r.Compare(that) <= 0 }
func (r *Common_Rational) Ge(that *Common_Rational) bool       { return r.Compare(that) >= 0 }

func (r *Common_Rational) Equals(obj any) bool {
    r.requireOrdinarySourceRational()
	that, ok := obj.(*Common_Rational)
	if ok&&that!=nil{that.requireOrdinarySourceRational()}
	return ok && r.numerator.Cmp(that.numerator) == 0 && r.denominator.Cmp(that.denominator) == 0
}

func (r *Common_Rational) HashCode() int32 {
    r.requireOrdinarySourceRational()
	return Common.GenerateHashCode(r.n, r.d)
}

func (r *Common_Rational) String() string {
    r.requireOrdinarySourceRational()
	return r.str.Get(func() string {
		return fmt.Sprintf("%s/%s", r.numerator.String(), r.denominator.String())
	})
}

// Common_RationalObjT is the companion object Rational of Common.
type Common_RationalObjT struct {
	zero *Common_Rational
	one  *Common_Rational
}

var Common_RationalObj = &Common_RationalObjT{
	zero: NewCommon_Rational(big.NewInt(0), big.NewInt(1)),
	one:  NewCommon_Rational(big.NewInt(1), big.NewInt(1)),
}

func (o *Common_RationalObjT) Zero() *Common_Rational { return o.zero }
func (o *Common_RationalObjT) One() *Common_Rational  { return o.one }

func (*Common_RationalObjT) Apply(numer, denom *big.Int) *Common_Rational {
	return NewCommon_Rational(numer, denom)
}

func (*Common_RationalObjT) Unapply(r *Common_Rational) rt.Option[rt.Tuple2[*big.Int, *big.Int]] {
 r.requireOrdinarySourceRational()
	return rt.Some(rt.T2(r.numerator, r.denominator))
}
