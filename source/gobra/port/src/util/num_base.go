// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/NumBase.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

type NumBase int

func (n NumBase) Base() int { return int(n) }

const (
	Binary      NumBase = 2
	Octal       NumBase = 8
	Hexadecimal NumBase = 16
	Decimal     NumBase = 10
)
