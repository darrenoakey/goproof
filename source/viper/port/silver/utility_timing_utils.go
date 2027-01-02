// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/TimingUtils.scala

package silver

import (
	"fmt"
	"time"

	"gobra-direct/viper/rt"
)

// TimingUtils is a trait providing time formatting and measurement utilities.
type TimingUtils interface {
	Is_TimingUtils()
	FormatTimeForTable(millis int64) string
	FormatTime(millis int64) string
}

// TimingUtilsBase holds the default implementations of the TimingUtils trait.
type TimingUtilsBase struct{ _ byte }

func (*TimingUtilsBase) Is_TimingUtils() {}

// FormatTimeForTable formats a time in milliseconds with fixed column width.
func (*TimingUtilsBase) FormatTimeForTable(millis int64) string {
	if millis > 1000 {
		return fmt.Sprintf("%6s sec ", rt.FormatF(float64(millis)*1.0/1000, 2))
	}
	return fmt.Sprintf("%6s msec", fmt.Sprint(millis))
}

// FormatTime formats a time in milliseconds.
func (*TimingUtilsBase) FormatTime(millis int64) string {
	if millis > 1000 {
		return rt.FormatF(float64(millis)*1.0/1000, 2) + " sec"
	}
	return fmt.Sprintf("%s msec", fmt.Sprint(millis))
}

// TimingUtils_Time measures the time it takes to execute `f` and returns the result of `f`
// as well as the required time.
func TimingUtils_Time[T any](f func() T) (T, int64) {
	start := time.Now().UnixMilli()
	r := f()

	return r, time.Now().UnixMilli() - start
}
