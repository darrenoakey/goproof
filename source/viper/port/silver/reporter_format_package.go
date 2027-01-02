// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/reporter/format/package.scala

package silver

import (
	"fmt"
	"time"

	"gobra-direct/viper/rt"
)

// FormatPkgT is the package object reporter.format.
type FormatPkgT struct{ _ byte }

var FormatPkg = &FormatPkgT{}

// FormatMillisReadably formats a duration in milliseconds for reading.
// The Java %T conversions format the long as a time in the default time zone (Go: time.Local).
func (*FormatPkgT) FormatMillisReadably(millis int64) string {
	const minute = int64(60 * 1000)
	const hour = int64(60 * minute)

	if millis < minute {
		return rt.FormatF(float64(float32(millis)/1000), 2) + "s"
	} else if millis < hour {
		t := time.UnixMilli(millis).Local()
		return fmt.Sprintf("%02dm:%02ds", t.Minute(), t.Second())
	}
	t := time.UnixMilli(millis % hour).Local()
	return fmt.Sprintf("%dh:%02dm:%02ds", millis/hour, t.Minute(), t.Second())
}
