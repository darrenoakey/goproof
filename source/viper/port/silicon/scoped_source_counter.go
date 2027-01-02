// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Utils.scala59–85 Counter, signed Scala Int.
package silicon
import "gobra-direct/viper/silver"
type sourceCounterOwner struct{self *Counter;firstValue,nextValue int32}
func sourceNewCounter(first int32)*Counter{
 x:=&Counter{firstValue:int(first),nextValue:int(first)};x.sourceCounter=&sourceCounterOwner{x,first,first};return x
}
func sourceCounterKnown(x *Counter)bool{return x!=nil&&x.sourceCounter!=nil&&x.sourceCounter.self==x&&int(x.sourceCounter.firstValue)==x.firstValue&&int(x.sourceCounter.nextValue)==x.nextValue}
func(x *Counter)requireSourceCounter(){if !sourceCounterKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Counter owner unavailable"})}}
func sourceCounterNext(x *Counter)(int32,bool){
 if !sourceCounterKnown(x){return 0,false};o:=x.sourceCounter
 n:=o.nextValue;o.nextValue+=1;x.nextValue=int(o.nextValue);return n,true
}
func sourceCounterReset(x *Counter)bool{if !sourceCounterKnown(x){return false};o:=x.sourceCounter;o.nextValue=o.firstValue;x.nextValue=int(o.nextValue);return true}
func sourceCounterClone(x *Counter)(*Counter,bool){
 if !sourceCounterKnown(x){return nil,false};o:=x.sourceCounter
 cloned:=sourceNewCounter(o.firstValue);cloned.sourceCounter.nextValue=o.nextValue;cloned.nextValue=int(o.nextValue);return cloned,true
}
