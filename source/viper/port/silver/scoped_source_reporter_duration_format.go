// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original reporter/format/package.scala10–21. Java Formatter locale
// and date fields remain mandatory actual effects, not Go substitutes.
package silver
import "gobra-direct/viper/deps/scallop"
func ScopedSourceFormatMillisReadably(millis int64,seconds func(float32)(string,bool),minuteSeconds func(int64)(string,bool),hourMinuteSeconds func(int64,int64)(string,bool))(string,bool){
 if seconds==nil||minuteSeconds==nil||hourMinuteSeconds==nil{return "",false}
 minute,k:=scallop.SourceTimeUnitMinutesMillis(1);if !k{return "",false}
 hour,k:=scallop.SourceTimeUnitHoursMillis(1);if !k{return "",false}
 if millis<minute{return seconds(float32(millis)/float32(1000))}
 if millis<hour{return minuteSeconds(millis)}
 return hourMinuteSeconds(millis/hour,millis%hour)
}
