// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/utility/Helpers.scala

package server

import "regexp"

// Helpers.scala: getArgListFromArgString. Separate file for the
// argument-only caller; the remaining Helpers methods share this type.
type HelpersT struct{ _ byte }
var Helpers = &HelpersT{}

func (*HelpersT) GetArgListFromArgString(argStr string) []string {
	possiblyQuotedString := regexp.MustCompile(`[^\s\x0b"']+|"[^"]*"|'[^']*'`)
	quotedString := regexp.MustCompile(`^["']([^\r\n\x{0085}\x{2028}\x{2029}]*)["']$`)
	matches := possiblyQuotedString.FindAllString(argStr, -1)
	args := make([]string, len(matches))
	for i, a := range matches {
		if parts := quotedString.FindStringSubmatch(a); parts != nil {
			args[i] = parts[1]
		} else {
			args[i] = a
		}
	}
	return args
}

