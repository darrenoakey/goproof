// Scala 2.13.18 Enumeration.scala and BigDecimal.RoundingMode.
// EPFL/Lightbend Apache 2.0; OpenJDK Oracle GPL2 Classpath exception.
// Source selected concrete RoundingMode object, actual id-only path.
package scallop
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/rt")
type sourceDecimalRoundingValue struct{outer *sourceDecimalRoundingEnumeration;id int32;name *string}
type sourceDecimalRoundingEnumeration struct{
 self *sourceDecimalRoundingEnumeration
 vmap *scalachamp.SourceMutableLookupMap[int32,*sourceDecimalRoundingValue]
 vset any;vsetDefined bool
 nmap *scalachamp.SourceMutableLookupMap[int32,string]
 nextId int32;nextName any;topId,bottomId int32
 values [8]*sourceDecimalRoundingValue
}
var sourceDecimalEnumCell rt.Lazy[*sourceDecimalRoundingEnumeration]
func sourceNewDecimalRoundingEnumeration()(*sourceDecimalRoundingEnumeration,bool){
 keys,k:=scalachamp.NewOps(func(a int32)(uint32,bool){return uint32(a),true},func(a,b int32)(bool,bool){return a==b,true},func(a,b int32)(bool,bool){return a==b,true});if !k{return nil,false}
 m:=&sourceDecimalRoundingEnumeration{};m.self=m
 // Original Enumeration(0) vmap then vset=null/false then nmap,
 // nextId/nextName/topId/bottomId. No reflection/values demand.
 m.vmap,k=scalachamp.NewSourceMutableLookupMap[int32,*sourceDecimalRoundingValue](keys);if !k{return nil,false};m.vset=nil;m.vsetDefined=false
 m.nmap,k=scalachamp.NewSourceMutableLookupMap[int32,string](keys);if !k{return nil,false};m.nextId=0;m.nextName=nil;m.topId=0;m.bottomId=0
 for i:=0;i<8;i++{
    // Original JRM ordinal demand, Enumeration.Value(i) evaluates
    // nextNameOrNull (selected null), then new Val and outerEnum.
    javaMode:=sourceScallopMathContextsValue().roundingModes[i];id:=javaMode.ordinal
    v:=&sourceDecimalRoundingValue{outer:m,id:id,name:nil}
    found,k:=m.vmap.Contains(id);if !k||found{return nil,false}
    if !m.vmap.AddOne(id,v){return nil,false};m.vsetDefined=false;m.nextId=id+1;if m.nextId>m.topId{m.topId=m.nextId};if id<m.bottomId{m.bottomId=id}
    m.values[i]=v
 };return m,true
}
func sourceDecimalRoundingEnumerationValue()(*sourceDecimalRoundingEnumeration,bool){
 return sourceDecimalEnumCell.GetQualified(sourceNewDecimalRoundingEnumeration,func(m *sourceDecimalRoundingEnumeration)bool{return m!=nil&&m.self==m&&m.vmap!=nil&&m.nmap!=nil})
}
func SourceMetricRoundHalfUp()(any,bool){m,k:=sourceDecimalRoundingEnumerationValue();if !k{return nil,false};return m.values[4],true}
func sourceMetricJavaRoundingMode(value any)(*sourceScallopRoundingMode,bool){
 v,k:=value.(*sourceDecimalRoundingValue);if !k||v==nil||v.outer==nil||v.outer.self!=v.outer||v.id!=4||v.outer.values[4]!=v{return nil,false}
 // Actual Scala JRM.valueOf(mode.id), selected ordinal 4.
 return sourceScallopMathContextsValue().roundingModes[v.id],true
}
