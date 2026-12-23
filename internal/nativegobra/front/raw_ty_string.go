package front

import (
	"encoding/hex"
	"go/ast"
	"go/token"
	"math/big"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Values of type string, lane types. In Gobra a string is a number that names it
// (StringEncoding.scala). What is known of those numbers, and all that is stated here:
//
//   - literals with other bytes are other strings (unique functions, makeFunc);
//   - a length is not negative, that of a literal is its number of bytes, and that of a
//     sum is the sum of the lengths (genDomain);
//   - a part s[l:h] needs 0 <= l, l <= h and h <= len(s), and has the length h-l (strSlice);
//   - a byte s[i] needs 0 <= i and i < len(s) (stringIndexFunc). Nothing bounds it.
//
// < and the like compare the numbers (MemoryEncoding.scala:24-27): a total order of which
// nothing more is known, so "a" < "b" does not hold. Neither does "a"+"b" == "ab". Go
// defines both; here, as in Gobra, they fail.
//
// The value is a collValue of the sort that the lane of collections gives to strings, so
// that sets and maps of them are the same terms. Not compiled.

func init() {
	values := map[string]func(*jumpRun, ast.Expr, jumpState) any{
		"literal":                tyLiteralValue,
		"constant:string":        tyConstantString, // needs REQUESTS 20
		"bin:+:string":           tyStringSum,
		"call:len:string":        tyStringLength,
		"index:string":           tyStringByte,
		"slice:string":           tyStringPart,
		"call:conversion:string": tyToString,
	}
	for _, op := range []string{"==", "!=", "===", "!=="} {
		values["bin:"+op+":string"] = tyEqualValue
	}
	for _, op := range []string{"<", "<=", ">", ">="} {
		values["bin:"+op+":string"] = tyStringOrder
	}
	feAddLowering("types strings", feLowering{
		Values: values,
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){
			"string": func(r *jumpRun, name string, _ *feType, s jumpState) (any, jumpState) {
				return collValue{r.logic().Fresh(name, tyStringSort)}, s
			},
		},
		Zero: map[string]func(*jumpRun, *feType) any{
			"string": func(r *jumpRun, _ *feType) any { return tyString(r, "") },
		},
	})
}

var tyStringSort = collSort(feString)

// tyStringFunc is an uninterpreted function from strings to integers.
func tyStringFunc(r *jumpRun, name string, of *logic.Term) *logic.Term {
	b := r.logic()
	return b.Apply(b.Func("string "+name, []*logic.Sort{tyStringSort}, logic.IntSort()), of)
}

// tyLengthOf is len(s), with the fact that it is not negative.
func tyLengthOf(r *jumpRun, s *logic.Term) *logic.Term {
	b := r.logic()
	n := tyStringFunc(r, "length", s)
	r.always(b.Le(b.Int(0), n))
	return n
}

// tyString is the literal with these bytes. Its number is made of them, so that two
// literals are equal only if they have the same.
func tyString(r *jumpRun, bytes string) collValue {
	b := r.logic()
	s := b.Const("string literal "+hex.EncodeToString([]byte(bytes)), tyStringSort)
	number := new(big.Int).SetBytes(append([]byte{1}, bytes...))
	r.always(b.Eq(tyStringFunc(r, "number", s), b.BigInt(number)), b.Eq(tyLengthOf(r, s), b.Int(int64(len(bytes)))))
	return collValue{s}
}

// tyStringTerm is the term of an operand of type string, or nil if the run has stopped.
func tyStringTerm(r *jumpRun, e ast.Expr, s jumpState) *logic.Term {
	v := r.value(e, s)
	if r.err != nil {
		return nil
	}
	if t := collTerm(v); t != nil && t.Sort().Equal(tyStringSort) {
		return t
	}
	tyRefuse(r, e.Pos(), "a string in a form of its own")
	return nil
}

// ---- literals and constants

// tyLiteralValue is a literal of a basic type. Of the numbers it takes the integers, in the
// place of any integer type; one in the place of a permission is heap's.
func tyLiteralValue(r *jumpRun, e ast.Expr, _ jumpState) any {
	l := tyChecker(r)
	if x, ok := feUnparen(e).(*ast.BasicLit); ok && x.Kind == token.STRING {
		return tyConstantString(r, e, jumpState{})
	}
	t, want := feUnder(feSingle(l.c.typeOf(e))), l.c.context(e)
	if n := l.c.constInt(e); n != nil && feIsInt(t) && (want == nil || !feBad(want) && feIsInt(feUnder(feSingle(want)))) {
		return sliceInt{c: new(big.Int).Set(n)}
	}
	return l.stop(r, e, "this literal", "")
}

// tyConstantString is a literal, or the name of a constant, which has the value of its
// whole expression (Desugar.scala:561-563, constSpecD). constString follows no names, as in
// Gobra, so the name is followed here, to its declaration and no further: an expression
// with another name in it is no constant there, and a type error (review T73).
func tyConstantString(r *jumpRun, e ast.Expr, _ jumpState) any {
	c := tyChecker(r).c
	s, ok := c.constString(e)
	if !ok {
		c.constantNamed(c.plain(e), func(value ast.Expr) { s, ok = c.constString(value) })
	}
	if !ok {
		return tyRefuse(r, e.Pos(), "a constant string whose bytes are not known")
	}
	return tyString(r, s)
}

// ---- operators

func tyStringSum(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.BinaryExpr)
	p := tyStringTerm(r, x.X, s)
	q := tyStringTerm(r, x.Y, s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	sum := b.Apply(b.Func("string sum", []*logic.Sort{tyStringSort, tyStringSort}, tyStringSort), p, q)
	r.always(b.Eq(tyLengthOf(r, sum), b.Add(tyLengthOf(r, p), tyLengthOf(r, q))))
	return collValue{sum}
}

// tyStringOrder compares the numbers. Two strings with one number are one string.
func tyStringOrder(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.BinaryExpr)
	p := tyStringTerm(r, x.X, s)
	q := tyStringTerm(r, x.Y, s)
	if r.err != nil {
		return sliceFalse
	}
	b := r.logic()
	m, n := tyStringFunc(r, "order", p), tyStringFunc(r, "order", q)
	r.always(b.Implies(b.Eq(m, n), b.Eq(p, q)))
	switch x.Op {
	case token.LSS:
		return termBool(b.Lt(m, n))
	case token.LEQ:
		return termBool(b.Le(m, n))
	case token.GTR:
		return termBool(b.Lt(n, m))
	}
	return termBool(b.Le(n, m))
}

func tyStringLength(r *jumpRun, e ast.Expr, s jumpState) any {
	t := tyStringTerm(r, feUnparen(e).(*ast.CallExpr).Args[0], s)
	if r.err != nil {
		return sliceNum(0)
	}
	return r.termInt(tyLengthOf(r, t))
}

// tyStringNeeds asks for the requires of one of Gobra's own functions on strings. Viper
// reports its failure as that of a call, whatever the statement is.
func tyStringNeeds(r *jumpRun, s jumpState, at token.Pos, goals ...*logic.Term) {
	// After a failure the path is over; the point is recorded and decides.
	r.check(s, termBool(r.logic().And(goals...)), feCallReason, r.at(at))
}

func tyStringByte(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.IndexExpr)
	t := tyStringTerm(r, x.X, s)
	if r.err != nil {
		return sliceNum(0)
	}
	i := r.intTerm(tyIndexOf(r, x.Index, s))
	if r.err != nil {
		return sliceNum(0)
	}
	b := r.logic()
	tyStringNeeds(r, s, x.Pos(), b.Le(b.Int(0), i), b.Lt(i, tyLengthOf(r, t)))
	return r.termInt(b.Apply(b.Func("string byte", []*logic.Sort{tyStringSort, logic.IntSort()}, logic.IntSort()), t, i))
}

func tyStringPart(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.SliceExpr)
	t := tyStringTerm(r, x.X, s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	low, high := b.Int(0), tyLengthOf(r, t)
	if x.Low != nil {
		low = r.intTerm(tyIndexOf(r, x.Low, s))
	}
	if x.High != nil {
		high = r.intTerm(tyIndexOf(r, x.High, s))
	}
	if r.err != nil {
		return nil
	}
	in := b.And(b.Le(b.Int(0), low), b.Le(low, high), b.Le(high, tyLengthOf(r, t)))
	tyStringNeeds(r, s, x.Pos(), in)
	part := b.Apply(b.Func("string part", []*logic.Sort{tyStringSort, logic.IntSort(), logic.IntSort()}, tyStringSort), t, low, high)
	r.always(b.Implies(in, b.Eq(tyLengthOf(r, part), b.Sub(high, low))))
	return collValue{part}
}

// ---- conversions

// tyToString is T(x) for a string type T. From another string type it changes nothing.
// From a slice of bytes it is a function of what the slice holds (byteSliceToStrFunc),
// and needs some permission to each byte. Only the length of the result is stated here:
// what is said of its bytes in the ensures is missing, so whatever depends on the result
// may be proved, and a counterexample decides nothing.
func tyToString(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.CallExpr)
	from := feUnder(feSingle(feTypeOf(r, x.Args[0])))
	switch {
	case from != nil && from.Kind == "string":
		if t := tyStringTerm(r, x.Args[0], s); t != nil {
			return collValue{t}
		}
		return nil
	case from == nil || from.Kind != "slice" || feCanonical(from.Elem.Kind) != "uint8":
		return tyRefuse(r, e.Pos(), "a conversion of %s to a string", feTypeOf(r, x.Args[0]))
	}
	v := r.value(x.Args[0], s)
	if r.err != nil {
		return nil
	}
	bytes, ok := v.(heapSlice)
	if !ok {
		return tyRefuse(r, e.Pos(), "a slice of bytes in a form of its own")
	}
	readable := sliceReadable(r, s, bytes)
	if readable == nil {
		return tyRefuse(r, e.Pos(), "a slice of bytes whose permission is not known")
	}
	r.check(s, termBool(readable), failure("precondition_error", "permission_error"), r.at(x.Pos()))
	b := r.logic()
	t := b.Fresh("string of bytes", tyStringSort)
	r.incomplete(t.Name())
	r.define(t, b.Implies(b.Le(b.Int(0), bytes.length), b.Eq(tyStringFunc(r, "length", t), bytes.length)))
	return collValue{t}
}
