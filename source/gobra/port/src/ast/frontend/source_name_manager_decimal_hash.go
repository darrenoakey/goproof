// Source-only prerequisite: Scala 2.13.18 BigDecimal.scala:373–380,
// Statics.java:55–77; OpenJDK jdk-21+35 BigDecimal.doubleValue /
// fullDoubleValue and stripTrailingZeros, BigInteger.hashCode.
// Gobra Ast.scala:436 and ParseTreeTranslator.scala:180–192.
// The exact parser value witness is independent of the native binary
// projection. No map consumer is activated; extreme source exception
// boundaries remain explicitly unadmitted where not proven.
package frontend

import (
    "math"
    "math/big"
    "math/bits"
    "strconv"
    "strings"

    "gobra-direct/util"
)

// The witnessed canonical BigDecimal.toString retains the original scale.
// Its adjusted exponent need not fit a JVM Int, but its scale must.
// Reconstruct only the written coefficient; never expand an exponent.
func nameManagerSourceDecimalParts(n *PFloatLit,key parsedDecimalEqualityKey)(parsedDecimalParts,bool) {
    text:=n.decimalText
    if len(text)==0||len(text)>math.MaxInt32{return parsedDecimalParts{},false}
    negative:=strings.HasPrefix(text,"-")
    if negative{text=text[1:]}
    var exponent int64
    if i:=strings.IndexAny(text,"eE");i>=0{
        var err error
        exponent,err=strconv.ParseInt(text[i+1:],10,64)
        if err!=nil||exponent < -2*int64(math.MaxInt32)-1||exponent>2*int64(math.MaxInt32)+1{return parsedDecimalParts{},false}
        text=text[:i]
    }
    before,after,_:=strings.Cut(text,".")
    scale:=int64(len(after))-exponent
    if scale<math.MinInt32||scale>math.MaxInt32{return parsedDecimalParts{},false}
    digits:=before+after
    if len(digits)==0||len(digits)>math.MaxInt32{return parsedDecimalParts{},false}
    for i:=0;i<len(digits);i++{if digits[i]<'0'||digits[i]>'9'{return parsedDecimalParts{},false}}
    coefficient:=strings.TrimLeft(digits,"0")
    if coefficient==""{coefficient="0";negative=false}
    p:=parsedDecimalParts{negative:negative,coefficient:coefficient,scale:scale}
    return p,p.equalityKey()==key
}

// Strict upper bound on a positive integer with at most d decimal
// digits (3.32193 > log2(10)). This is a Java BigInteger range proof,
// not a token/scale cap. No zero expansion or power allocation.
func nameManagerDecimalBitUpper(d int64) int64 { return (d*332193+99999)/100000 }

// Scala Statics.doubleHash: test primitive int, Java saturating long
// conversion (not Go's out-of-range conversion), exact Float, then
// binary64. The long promotion comparison includes the rounded 2^63
// boundary, where Java Long.MAX_VALUE converts back to that double.
func nameManagerScalaDoubleHash(d float64) uint32 {
    if d>=math.MinInt32&&d<=math.MaxInt32&&math.Trunc(d)==d{return uint32(int32(d))}
    var lv int64
    if d>=0x1p63{lv=math.MaxInt64}else if d<=-0x1p63{lv=math.MinInt64}else{lv=int64(d)}
    if float64(lv)==d{u:=uint64(lv);return uint32(u)^uint32(u>>32)}
    f:=float32(d)
    if float64(f)==d{return math.Float32bits(f)}
    u:=math.Float64bits(d)
    return uint32(u)^uint32(u>>32)
}

// Java BigInteger.hashCode differs from Scala BigInt's unified primitive
// hash. Fold the actual magnitude's unsigned 32-bit words, then apply sign.
func nameManagerJavaUnscaledHash(digits string,negative bool)(uint32,bool) {
    if len(digits)==0||nameManagerDecimalBitUpper(int64(len(digits)))>math.MaxInt32{return 0,false}
    n,ok:=new(big.Int).SetString(digits,10)
    if !ok||n.Sign()<0{return 0,false}
    magnitude:=n.Bytes()
    var h uint32
    width:=len(magnitude)%4
    if width==0{width=4}
    for i:=0;i<len(magnitude);{
        var word uint32
        for j:=0;j<width;j++{word=word<<8|uint32(magnitude[i+j])}
        h=h*31+word
        i+=width
        width=4
    }
    if negative{h=0-h}
    return h,true
}

// Source isDecimalDouble compares the decimal value to the exact JDK21
// Double.toString decimal after rounding to binary64. A selected finite
// binary64 decimal has at most 17 significant digits; a normalized value
// with more cannot equal it. For the admitted comparison range, Go's
// documented IEEE round-to-nearest, ties-to-even ParseFloat supplies the
// rounded binary64, and the existing exact JDK21 display law selects the
// comparison decimal. This never uses PFloatLit.Lit as the source value.
func nameManagerDecimalDoubleHash(parts parsedDecimalParts,key parsedDecimalEqualityKey)(uint32,bool,bool) {
    width:=int64(len(parts.coefficient))-parts.scale
    // Far outside the binary64 domain the JDK's qb test returns
    // infinity or zero before powers. A nonzero source value equals neither.
    if width>=311||width<=-325{return 0,false,true}
    // In the remaining JDK fullDoubleValue path, qb lies in
    // [-1076,1025]; ql=qb-P-3, hence shift magnitude <=1132.
    // Prove the original coefficient/pow10 intermediate bit lengths
    // stay within Java BigInteger's range. Near-limit inconclusive cases
    // are not assigned a made-up hash or evaluated with huge powers.
    if parts.scale>0&&(nameManagerDecimalBitUpper(int64(len(parts.coefficient)))+1132>math.MaxInt32||
        nameManagerDecimalBitUpper(parts.scale)+1132>math.MaxInt32){return 0,false,false}
    if len(key.significant)>17{return 0,false,true}
    text:=key.significant+"e"+strconv.FormatInt(key.power,10)
    if key.negative{text="-"+text}
    d,err:=strconv.ParseFloat(text,64)
    if math.IsInf(d,0){return 0,false,true}
    if err!=nil||math.IsNaN(d){return 0,false,false}
    if d==0{return 0,false,true}
    decimal,known:=sourceParsedDecimalKey(ParsedHexFloatDisplay(d))
    if !known{return 0,false,false}
    if decimal!=key{return 0,false,true}
    return nameManagerScalaDoubleHash(d),true,true
}

func nameManagerSourceFloatValueHash(n *PFloatLit)(uint32,bool) {
    key,ok:=parsedSourceFloatEqualityKey(n)
    if !ok{return 0,false}
    parts,ok:=nameManagerSourceDecimalParts(n,key)
    if !ok{return 0,false}
    // Every zero representation either hashes through BigInt zero or
    // decimal(double zero), both hash to zero irrespective of scale.
    if key.significant=="0"{return 0,true}
    if nameManagerDecimalBitUpper(int64(len(parts.coefficient)))>math.MaxInt32{return 0,false}
    // Scala isWhole: scale <= 0 or stripTrailingZeros.scale <= 0.
    // For nonzero exact normalized coefficient this means power>=0.
    whole:=key.power>=0
    width:=int64(len(parts.coefficient))-parts.scale
    // Preserve Scala Int subtraction, including overflow. Its first
    // branch expands the integer only below the literal source threshold.
    if whole && int32(width)<4934{
        if width<1||width>=4934{return 0,false} // wrapped source exceptional magnitude
        text:=key.significant+strings.Repeat("0",int(key.power))
        if key.negative{text="-"+text}
        n,ok:=new(big.Int).SetString(text,10)
        if !ok{return 0,false}
        return util.ScalaBigIntValueHash(n)
    }
    if value,decimal,known:=nameManagerDecimalDoubleHash(parts,key);!known{return 0,false}else if decimal{return value,true}
    // Else source stripTrailingZeros then scaleByPowerOfTen(scale).
    // A normalized Java scale outside Int32 is a source exception
    // boundary, not a successful hash. The scale-to-zero operation
    // leaves the normalized coefficient itself, requiring no zero power.
    scale:=-key.power
    if scale<math.MinInt32||scale>math.MaxInt32{return 0,false}
    coefficient,ok:=nameManagerJavaUnscaledHash(key.significant,key.negative)
    if !ok{return 0,false}
    mixed:=bits.RotateLeft32(uint32(int32(scale))*0xcc9e2d51,15)*0x1b873593
    return coefficient^mixed,true
}
