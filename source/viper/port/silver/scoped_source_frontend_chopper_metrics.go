// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Chopper.scala132–207 actual Scala decimal operations. System.nanoTime
// is an original native Java boundary; actual clock witness unbound.
package silver
import "gobra-direct/viper/deps/scallop"
type sourceChopperNanoTimeWitness struct{self *sourceChopperNanoTimeWitness;invoke func()(int64,bool)}
func sourceNewChopperMetricEffects(clock *sourceChopperNanoTimeWitness)(*sourceChopperMetricEffects,bool){
 if clock==nil||clock.self!=clock||clock.invoke==nil{return nil,false}
 o:=&sourceChopperMetricEffects{nanoTime:func()(int64,bool){if clock.self!=clock||clock.invoke==nil{return 0,false};return clock.invoke()},decimalInt:scallop.SourceMetricDecimalInt,decimalDouble:scallop.SourceMetricDecimalDouble,halfUp:scallop.SourceMetricRoundHalfUp,setScale:scallop.SourceMetricDecimalSetScale};o.self=o;return o,true
}
func sourceBindFrontendChopperClock(b *SilFrontendBase,clock *sourceChopperNanoTimeWitness)bool{
 effects,k:=sourceNewChopperMetricEffects(clock);if !k{return false};return sourceBindFrontendChopperEffects(b,effects)
}
