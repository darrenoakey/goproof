// Source: pinned Gobra ParseTreeTranslator.scala:180-192, Scala BigDecimal
// constructor and JDK 21 hexadecimal binary64/decimal selection laws.
// Retain the source value witness when the actual parser constructs the node.
package frontend

import (
    "math"
    "math/big"
    "strconv"
    "strings"
)

type parsedSourceFloatWitness struct {
    token,decimal string
    key parsedDecimalEqualityKey
    // Copy owns the binary mantissa/precision/sign independent of public Lit.
    binary *big.Float
}

// SourceFloatParseFailure preserves the parser's prior NumberFormat input
// text or its special infinite hexadecimal literal diagnostic.
type SourceFloatParseFailure struct {
    Text string
    HexOverflow bool
}

// ParseSourceFloatLiteral owns the actual parser token-to-value operation.
// The parser performs the same one binary projection as before. A witness
// is captured from that operation, not inferred from arbitrary constructor
// arguments, and no second numeric parse is required during equality.
func ParseSourceFloatLiteral(token string) (*PFloatLit,*SourceFloatParseFailure) {
    var text string
    hex:=strings.HasPrefix(token,"0x")||strings.HasPrefix(token,"0X")
    if hex {
        bits,admitted,finite:=RoundParsedHexFloat64Bits(token)
        if !admitted{return nil,&SourceFloatParseFailure{Text:token}}
        if !finite{return nil,&SourceFloatParseFailure{HexOverflow:true}}
        text=ParsedHexFloatDisplay(math.Float64frombits(bits))
    } else {
        text=strings.ReplaceAll(token,"_","")
        if !parsedDecimalEqualityToken.MatchString(token) {
            return nil,&SourceFloatParseFailure{Text:text}
        }
    }
    decimal,ok:=CanonicalParsedFloatDecimal(text)
    if !ok{return nil,&SourceFloatParseFailure{Text:text}}
    value,_,err:=big.ParseFloat(text,10,uint(max(128,4*len(text))),big.ToNearestEven)
    if err!=nil{return nil,&SourceFloatParseFailure{Text:text}}
    if value.Sign()==0{value.SetInt64(0)}
    node:=NewParsedPFloatLit(value,decimal,token)
    key,known:=sourceParsedDecimalKey(text)
    // A finite source decimal may have an infinite native big.Float projection
    // after the existing decimal parse. The exact source key is independent of
    // that approximation; capture the actual projection as the integrity witness.
    // This does not repair any other consumers of Lit. Hex overflow is rejected
    // earlier and a finite binary64's decimal projection must remain finite.
    if known&&len(token)<=math.MaxInt32&&(!hex||!value.IsInf()) {
        node.parsedWitness=&parsedSourceFloatWitness{
            token:token,decimal:decimal,key:key,binary:new(big.Float).Copy(value),
        }
    }
    return node,nil
}

// sourceParsedDecimalKey uses the exact coefficient and signed JVM int
// exponent/scale. It never constructs powers of ten or expands the exponent
// into digits. Source tokens are ASCII and the JVM String length is int32.
func sourceParsedDecimalKey(text string) (parsedDecimalEqualityKey,bool) {
    if len(text)>math.MaxInt32{return parsedDecimalEqualityKey{},false}
    negative:=strings.HasPrefix(text,"-")
    if negative||strings.HasPrefix(text,"+"){text=text[1:]}
    var exponent int64
    if i:=strings.IndexAny(text,"eE");i>=0{
        var err error
        exponent,err=strconv.ParseInt(text[i+1:],10,32)
        if err!=nil{return parsedDecimalEqualityKey{},false}
        text=text[:i]
    }
    whole,fraction,_:=strings.Cut(text,".")
    scale:=int64(len(fraction))-exponent
    if scale<math.MinInt32||scale>math.MaxInt32{return parsedDecimalEqualityKey{},false}
    digits:=whole+fraction
    if len(digits)==0{return parsedDecimalEqualityKey{},false}
    for i:=0;i<len(digits);i++{
        if digits[i]<'0'||digits[i]>'9'{return parsedDecimalEqualityKey{},false}
    }
    coefficient:=strings.TrimLeft(digits,"0")
    if coefficient==""{coefficient="0";negative=false}
    return (parsedDecimalParts{negative:negative,coefficient:coefficient,scale:scale}).equalityKey(),true
}

func (n *PFloatLit) sourceFloatWitnessKey() (parsedDecimalEqualityKey,bool) {
    if n==nil||n.parsedWitness==nil||n.Lit==nil{return parsedDecimalEqualityKey{},false}
    proof:=n.parsedWitness
    if proof.binary==nil||proof.token!=n.parsedToken||proof.decimal!=n.decimalText||
        proof.binary.IsInf()!=n.Lit.IsInf()||
        proof.binary.Cmp(n.Lit)!=0||proof.binary.Prec()!=n.Lit.Prec()||
        proof.binary.Mode()!=n.Lit.Mode()||proof.binary.Acc()!=n.Lit.Acc()||
        proof.binary.Signbit()!=n.Lit.Signbit(){
        return parsedDecimalEqualityKey{},false
    }
    return proof.key,true
}

// CanonicalParsedFloatDecimal is the existing parser-facing BigDecimal
// display law, shared with the separate closure-proof projection caller.
func CanonicalParsedFloatDecimal(text string) (string, bool) {
	sign := ""
	if strings.HasPrefix(text, "-") || strings.HasPrefix(text, "+") {
		if text[0] == '-' {
			sign = "-"
		}
		text = text[1:]
	}
	var exponent int64
	if i := strings.IndexAny(text, "eE"); i >= 0 {
		var err error
		exponent, err = strconv.ParseInt(text[i+1:], 10, 32)
		if err != nil {
			return "", false
		}
		text = text[:i]
	}
	whole, fraction, _ := strings.Cut(text, ".")
	scale := int64(len(fraction)) - exponent
	if scale < math.MinInt32 || scale > math.MaxInt32 {
		return "", false
	}
	digits := whole + fraction
	if digits == "" {
		return "", false
	}
	for _, digit := range digits {
		if digit < '0' || digit > '9' {
			return "", false
		}
	}
	digits = strings.TrimLeft(digits, "0")
	if digits == "" {
		sign, digits = "", "0"
	}
	adjusted := int64(len(digits)) - 1 - scale
	if scale >= 0 && adjusted >= -6 {
		if scale == 0 {
			return sign + digits, true
		}
		point := len(digits) - int(scale)
		if point > 0 {
			return sign + digits[:point] + "." + digits[point:], true
		}
		return sign + "0." + strings.Repeat("0", -point) + digits, true
	}
	coefficient := digits[:1]
	if len(digits) > 1 {
		coefficient += "." + digits[1:]
	}
	eSign := ""
	if adjusted >= 0 {
		eSign = "+"
	}
	return sign + coefficient + "E" + eSign + strconv.FormatInt(adjusted, 10), true
}
