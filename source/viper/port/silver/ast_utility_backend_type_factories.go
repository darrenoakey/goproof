// Source: Silver src/main/scala/viper/silver/ast/utility/BackendTypeFactories.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// BVFactory is a factory for fixed-size bitvectors that offers convenient access to bitvector types, as well as
// function definitions for unary and binary functions on bitvectors, as well as conversions from and
// to integers.
type BVFactory struct {
	size            int
	interpretations rt.Lazy[rt.Map[string, string]]
	typ             rt.Lazy[*BackendType]
	name            rt.Lazy[string]
}

// NewBVFactory constructs a BVFactory (case class constructor).
func NewBVFactory(size int) *BVFactory {
	return &BVFactory{size: size}
}

func (b *BVFactory) ProductPrefix() string { return "BVFactory" }
func (b *BVFactory) ProductElements() []any {
	return []any{b.size}
}

func (b *BVFactory) Size() int { return b.size }

func (b *BVFactory) Interpretations() rt.Map[string, string] {
	return b.interpretations.Get(func() rt.Map[string, string] {
		return rt.MapOf(
			rt.Tuple2[string, string]{F1: "Boogie", F2: fmt.Sprintf("bv%d", b.size)},
			rt.Tuple2[string, string]{F1: "SMTLIB", F2: fmt.Sprintf("(_ BitVec %d)", b.size)},
		)
	})
}

func (b *BVFactory) Typ() *BackendType {
	return b.typ.Get(func() *BackendType {
		return NewBackendType(b.Name(), b.Interpretations())
	})
}

func (b *BVFactory) Name() string {
	return b.name.Get(func() string {
		return fmt.Sprintf("BitVectorDomain%d", b.size)
	})
}

func (b *BVFactory) ConstructDomain(functions []*DomainFunc) *Domain {
	return NewDomain(b.Name(), functions, []DomainAxiom{}, []*TypeVar{}, rt.Some(b.Interpretations()), NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise xor
func (b *BVFactory) Xor(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvxor", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise bvxnor
func (b *BVFactory) Xnor(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvxnor", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise and
func (b *BVFactory) And(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvand", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise nand
func (b *BVFactory) Nand(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvnand", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise or
func (b *BVFactory) Or(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvor", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise nor
func (b *BVFactory) Nor(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvnor", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector addition
func (b *BVFactory) Add(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvadd", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector subtraction
func (b *BVFactory) Sub(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvsub", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector multiplication
func (b *BVFactory) Mul(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvmul", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector signed modulo
func (b *BVFactory) Smod(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvsmod", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector unsigned division
func (b *BVFactory) Udiv(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvudiv", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector unsigned remainder
func (b *BVFactory) Urem(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvurem", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector signed remainder
func (b *BVFactory) Srem(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvsrem", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector shift left
func (b *BVFactory) Shl(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvshl", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector unsigned (logical) shift right
func (b *BVFactory) Lshr(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvlshr", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector signed (arithmetical) shift right
func (b *BVFactory) Ashr(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvashr", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector bitwise not
func (b *BVFactory) Not(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvnot", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// bit vector unary minus
func (b *BVFactory) Neg(name string) *DomainFunc {
	return BackendFunc.Apply(name, "bvneg", name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (b *BVFactory) From_int(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("(_ int2bv %d)", b.size), name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", Int, NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (b *BVFactory) To_int(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("(_ bv2int %d)", b.size), name, Int, []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (b *BVFactory) From_nat(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("(_ nat2bv %d)", b.size), name, b.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", Int, NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (b *BVFactory) To_nat(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("(_ bv2nat %d)", b.size), name, Int, []*LocalVarDecl{NewLocalVarDecl("x", b.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

// RoundingModeT is the object RoundingMode, an Enumeration of rounding modes for floating point operations.
type RoundingModeT struct {
	rt.Enumeration
	rne, rna, rtp, rtn, rtz *rt.EnumValue
}

// RoundingMode holds the rounding modes for floating point operations.
var RoundingMode = newRoundingMode()

func newRoundingMode() *RoundingModeT {
	x := &RoundingModeT{}
	x.rne = x.NewValue("RNE")
	x.rna = x.NewValue("RNA")
	x.rtp = x.NewValue("RTP")
	x.rtn = x.NewValue("RTN")
	x.rtz = x.NewValue("RTZ")
	return x
}

func (x *RoundingModeT) RNE() *rt.EnumValue { return x.rne }
func (x *RoundingModeT) RNA() *rt.EnumValue { return x.rna }
func (x *RoundingModeT) RTP() *rt.EnumValue { return x.rtp }
func (x *RoundingModeT) RTN() *rt.EnumValue { return x.rtn }
func (x *RoundingModeT) RTZ() *rt.EnumValue { return x.rtz }

// FloatFactory is a factory for IEEE floating point numbers with "exp" bits for the exponent, "mant" bits for the significant,
// including the hidden bit, and a given rounding mode for all operations that use one.
// Offers access to types, unary and binary operations, comparisons, and conversions from and to
// bitvectors of size exp + mant.
type FloatFactory struct {
	mant            int
	exp             int
	roundingMode    *rt.EnumValue
	interpretations rt.Lazy[rt.Map[string, string]]
	typ             rt.Lazy[*BackendType]
	name            rt.Lazy[string]
}

// NewFloatFactory constructs a FloatFactory (case class constructor).
func NewFloatFactory(mant int, exp int, roundingMode *rt.EnumValue) *FloatFactory {
	return &FloatFactory{mant: mant, exp: exp, roundingMode: roundingMode}
}

func (f *FloatFactory) ProductPrefix() string { return "FloatFactory" }
func (f *FloatFactory) ProductElements() []any {
	return []any{f.mant, f.exp, f.roundingMode}
}

func (f *FloatFactory) Mant() int                   { return f.mant }
func (f *FloatFactory) Exp() int                    { return f.exp }
func (f *FloatFactory) RoundingMode() *rt.EnumValue { return f.roundingMode }

func (f *FloatFactory) Interpretations() rt.Map[string, string] {
	return f.interpretations.Get(func() rt.Map[string, string] {
		return rt.MapOf(
			rt.Tuple2[string, string]{F1: "Boogie", F2: fmt.Sprintf("float%de%d", f.mant, f.exp)},
			rt.Tuple2[string, string]{F1: "SMTLIB", F2: fmt.Sprintf("(_ FloatingPoint %d %d)", f.exp, f.mant)},
		)
	})
}

func (f *FloatFactory) Typ() *BackendType {
	return f.typ.Get(func() *BackendType {
		return NewBackendType(f.Name(), f.Interpretations())
	})
}

func (f *FloatFactory) Name() string {
	return f.name.Get(func() string {
		return fmt.Sprintf("FloatDomain%de%d", f.mant, f.exp)
	})
}

func (f *FloatFactory) ConstructDomain(functions []*DomainFunc) *Domain {
	return NewDomain(f.Name(), functions, []DomainAxiom{}, []*TypeVar{}, rt.Some(f.Interpretations()), NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Neg(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.neg", name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Abs(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.abs", name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Add(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("fp.add %s", rt.Str(f.roundingMode)), name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Sub(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("fp.sub %s", rt.Str(f.roundingMode)), name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Mul(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("fp.mul %s", rt.Str(f.roundingMode)), name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Div(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("fp.div %s", rt.Str(f.roundingMode)), name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Min(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.min", name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Max(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.max", name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Eq(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.eq", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Leq(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.leq", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Geq(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.geq", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Lt(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.lt", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) Gt(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.gt", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("y", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) IsZero(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.isZero", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) IsInfinite(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.isInfinite", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) IsNaN(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.isNaN", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) IsNegative(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.isNegative", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) IsPositive(name string) *DomainFunc {
	return BackendFunc.Apply(name, "fp.isPositive", name, Bool, []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) From_bv(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("(_ to_fp %d %d) ", f.exp, f.mant), name, f.Typ(), []*LocalVarDecl{NewLocalVarDecl("x", NewBVFactory(f.mant+f.exp).Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}

func (f *FloatFactory) To_bv(name string) *DomainFunc {
	return BackendFunc.Apply(name, fmt.Sprintf("(_ fp.to_sbv %d) %s ", f.exp+f.mant, rt.Str(f.roundingMode)), name, NewBVFactory(f.mant+f.exp).Typ(), []*LocalVarDecl{NewLocalVarDecl("x", f.Typ(), NoPosition, NoInfo, NoTrafos)}, NoPosition, NoInfo, NoTrafos)
}
