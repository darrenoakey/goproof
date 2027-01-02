// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original common.config VersionComparator.compare Scanner demand order.
package silicon
import "gobra-direct/viper/silver"
type sourceVersionScanner struct{self *sourceVersionScanner;delimiter func(string)bool;hasNextInt func()(bool,bool);nextInt func()(int32,bool)}
func(s *sourceVersionScanner)known()bool{return s!=nil&&s.self==s&&s.delimiter!=nil&&s.hasNextInt!=nil&&s.nextInt!=nil}
type sourceVersionComparatorWitness struct{
 self *sourceVersionComparatorWitness
 access func(*VersionComparatorT)(bool,bool) // actual stable module access
 scanner func(string)(*sourceVersionScanner,bool) // actual Java Scanner owner
}
func(w *sourceVersionComparatorWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.scanner!=nil}
func sourceVersionCompare(v,w *Version,e *sourceVersionComparatorWitness)(int32,bool){
 if !sourceVersionKnown(v)||!sourceVersionKnown(w)||!e.known(){return 0,false}
 actual:=VersionComparator;ok,k:=e.access(actual);if !k||!ok{return 0,false}
 first,second:=v.Version(),w.Version()
 scanner1,k:=e.scanner(first);if !k||!scanner1.known(){return 0,false}
 scanner2,k:=e.scanner(second);if !k||!scanner2.known()||scanner2==scanner1{return 0,false}
 if !scanner1.delimiter("\\.")||!scanner2.delimiter("\\."){return 0,false}
 for{
  a,k:=scanner1.hasNextInt();if !k{return 0,false};if !a{break}
  b,k:=scanner2.hasNextInt();if !k{return 0,false};if !b{break}
  c,k:=scanner1.nextInt();if !k{return 0,false};d,k:=scanner2.nextInt();if !k{return 0,false}
  if c>d{return 1,true};if c<d{return -1,true}
 }
 // Original separate repeated hasNextInt after the while; second
 // after first false only. Original scanner never closed here.
 a,k:=scanner1.hasNextInt();if !k{return 0,false};if a{return 1,true}
 b,k:=scanner2.hasNextInt();if !k{return 0,false};if b{return -1,true};return 0,true
}
func sourceRetainVersionComparator(v *Version,e *sourceVersionComparatorWitness)bool{
 if !sourceVersionKnown(v)||!e.known()||v.sourceVersion.comparator!=nil{return false}
 v.sourceVersion.comparator=e;return true
}
func sourceVersionComparison(v,w *Version)(int32,bool){
 if !sourceVersionKnown(v)||!sourceVersionKnown(w)||v.sourceVersion.comparator==nil||v.sourceVersion.comparator!=w.sourceVersion.comparator{return 0,false}
 return sourceVersionCompare(v,w,v.sourceVersion.comparator)
}
func sourceVersionComparisonRequired(v,w *Version)int32{
 n,k:=sourceVersionComparison(v,w);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Version comparator unavailable"})};return n
}
