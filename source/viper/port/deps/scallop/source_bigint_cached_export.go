// Selected exact Scala BigInt cached Int branch, shared actual module.
package scallop
import "strconv"
type SourceScalaBigInt = sourceScallopBigInt
func SourceScalaBigIntCachedInt(i int32)(*SourceScalaBigInt,bool){
 m:=sourceScallopBigIntModuleValue();if i<m.minCached||i>m.maxCached{return nil,false};return m.getCached(i),true
}
func SourceScalaBigIntCachedValue(x *SourceScalaBigInt)(int32,bool){
 m:=sourceScallopBigIntPublished;if x==nil||m==nil||x.long<int64(m.minCached)||x.long>int64(m.maxCached){return 0,false};i:=int32(x.long)
 if m.cache[i-m.minCached]!=x{return 0,false};return i,true
}
func SourceScalaBigIntCachedString(x *SourceScalaBigInt)(string,bool){i,k:=SourceScalaBigIntCachedValue(x);if !k{return "",false};return strconv.FormatInt(int64(i),10),true}
